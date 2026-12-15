module
public import LogRank.SolvableSquare.Evaluate
public import LogRank.SolvableSquare.Remainder

/-!
# A single bounded linear statistic for each pair sum

Use zero on an absorbing total or a sum inconsistent with the input
row. On all other inputs, the test acts on the product coefficient
space and has mean absolute value at most its normalized L² norm.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open MonoidRows Entropy.Law
variable {I : Type} [Fintype I] [DecidableEq I]

variable (η : Law (Key P)) (K : ℝ) (D : ℕ) (u : Key P → G → ℂ) (dec : Key P → Key P → Key P)
    (X : I → Key P)


def measure (J : Finset I) (g : G) (ω : Noise I G) (w : Key P) : (G → ℂ) →ₗ[ℝ] ℝ where
  toFun v := (polar (phaseArg η K D u dec X g ω (Inventory.incidence J)) *
    test P (row X) J ω (shift g v * charVal w)).re
  map_add' v z := by
    rw [show shift g (v+z) = shift g v + shift g z from rfl,add_mul,map_add,mul_add,Complex.add_re]
  map_smul' c v := by
    change _ = c • (_ : ℝ)
    rw [show shift g (c • v) = c • shift g v from rfl,smul_mul_assoc,← Complex.coe_smul,
      map_smul,Complex.coe_smul,mul_smul_comm,Complex.smul_re]

def functional (slot : (I → Key P) → Key P → Finset I) (s w : Key P) :
    (G → ℂ) →ₗ[ℝ] ℝ :=
  if (∑ i, X i) ≠ bad ∧ (∑ i, X i) = s+w then
    avgLin (uniform G) fun g => avgLin (uniform (Noise I G)) fun ω =>
      measure η K D u dec X (slot X s) g ω w
  else 0

theorem functional_bad (slot : (I → Key P) → Key P → Finset I) (w : Key P) :
    functional η K D u dec X slot bad w = 0 := by simp [functional]

theorem functional_le (slot : (I → Key P) → Key P → Finset I) (s w : Key P)
    {v : G → ℂ} (hv : Coeff (charVal s) v) :
    |functional η K D u dec X slot s w v| ≤ size v := by
  unfold functional
  split
  · rename_i he
    have hs : s+w ≠ bad := fun h => he.1 (he.2.trans h)
    have hc : Simple P (charVal s * charVal w) := by
      rw [← charVal_add hs]
      exact charVal_simple _
    rw [avgLin_apply]
    refine (abs_E_le _ _).trans (E_le_of_forall_le _ fun g _ => ?_)
    rw [avgLin_apply]
    refine (abs_E_le _ _).trans ?_
    refine (E_mono _ fun ω _ => polar_eval _ _).trans ?_
    refine (test_abs_le (row_simple he.1) _ _).trans ?_
    have hv' : Coeff (charVal s) (shift g v) := hv.shift g
    have hw : size (charVal w) = 1 := by rw [size,(charVal_simple w).energy_one,Real.sqrt_one]
    rw [tensor_size (charVal_simple s) (charVal_simple w) hc hv' (charVal_simple w).coeff,
      size_shift,hw,mul_one]
  rw [LinearMap.zero_apply,abs_zero]
  exact size_nonneg _

variable {η u}
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < η a → size (u a) = 1)

include hu hn in
theorem functional_unit (slot : (I → Key P) → Key P → Finset I)
    {a c : Key P} (ha : 0 < η a) (hc : 0 < η c) (w : Key P) :
    |functional η K D u dec X slot (a+c) w (u a * u c)| ≤ 1 := by
  by_cases h : a+c = bad
  · rw [h,functional_bad,LinearMap.zero_apply,abs_zero]
    exact zero_le_one
  have hs : Simple P (charVal a * charVal c) := by
    rw [← charVal_add h]
    exact charVal_simple _
  have hv : Coeff (charVal (a+c)) (u a * u c) := by
    rw [charVal_add h]
    exact (hu a).mul (hu c) (charVal_simple a) (charVal_simple c) hs
  refine (functional_le η K D u dec X slot _ w hv).trans ?_
  rw [tensor_size (charVal_simple a) (charVal_simple c) hs (hu a) (hu c),
    hn a ha,hn c hc,one_mul]

include hu in
theorem functional_mean (slot : (I → Key P) → Key P → Finset I) {j k : I} (h : j ≠ k) :
    (draw η I).E (fun t => functional η K D u dec t.1 slot (t.2 j + t.2 k) (remainder j k t.2)
      (u (t.2 j)*u (t.2 k))) ≤ ∑ s, size (bundle η u s) := by
  refine bundle_expectation η u h (fun X => functional η K D u dec X slot)
    (fun X => functional_bad η K D u dec X slot) ?_
  exact fun X s w => (le_abs_self _).trans
    (functional_le η K D u dec X slot s w (bundle_coeff hu s))

end LogRank.SolvableSquare
