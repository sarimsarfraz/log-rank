module

public import LogRank.Inventory.Balance.Compare

/-! Apply the comparison estimate to each sum fiber. Exponents may be
encoded in any finite abelian group as long as equal encoded pair sums
force equal multiset sums. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance.System

variable {I V Γ : Type} {d : ℕ} [AddCommGroup Γ] (X : System I V d)

structure Grading (k : I → Γ) : Prop where
  inj : Function.Injective k
  pair : ∀ i ∈ X.S ×ˢ X.S, ∀ j ∈ X.S ×ˢ X.S, k i.1 + k i.2 = k j.1 + k j.2 →
    X.e i.1 + X.e i.2 = X.e j.1 + X.e j.2

def fiber [DecidableEq Γ] (k : I → Γ) (z : Γ) :=
  (X.S ×ˢ X.S).filter fun i => k i.1 + k i.2 = z

variable [DecidableEq V] (t : Weights V)

def radius (i : I) : ℝ := Real.sqrt (t.M (X.e i))

def pairRadius (i : I × I) : ℝ := X.radius t i.1 * X.radius t i.2

def rescaled (a : I → ℂ) (i : I) : ℂ := (X.radius t i)⁻¹ • a i

lemma radius_nn (i : I) : 0 ≤ X.radius t i := Real.sqrt_nonneg _

lemma radius_sq (i : I) : X.radius t i ^ 2 = t.M (X.e i) := Real.sq_sqrt (t.M_nn _)

lemma pairRadius_nn (i : I × I) : 0 ≤ X.pairRadius t i :=
  mul_nonneg (X.radius_nn t _) (X.radius_nn t _)

lemma pairRadius_eq (i : I × I) :
    X.pairRadius t i = Real.sqrt (t.M (X.e i.1) * t.M (X.e i.2)) :=
  (Real.sqrt_mul (t.M_nn _) _).symm

variable {X t} {i : I} {a : I → ℂ} {k : I → Γ}

lemma rescaled_norm (ha : ‖a i‖ = X.p i) (t : Weights V) :
    ‖X.rescaled t a i‖ ^ 2 = X.q t i := by
  rw [rescaled, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, radius_sq, ha,
    inv_mul_eq_div, q]

lemma Covers.recover (h : X.Covers t) (hi : i ∈ X.S) (ha : ‖a i‖ = X.p i) :
    a i = X.radius t i • X.rescaled t a i := by
  by_cases hp : X.p i = 0
  · have hz := norm_eq_zero.mp (ha.trans hp)
    simp [rescaled, hz]
  have hr : 0 < X.radius t i := Real.sqrt_pos_of_pos (h.M_pos hi hp)
  rw [rescaled, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

lemma Balanced.norm_le (h : X.Balanced t) (hi : i ∈ X.S) (ha : ‖a i‖ = X.p i) :
    ‖X.rescaled t a i‖ ≤ Real.sqrt (X.Z t) * X.radius t i := by
  have hs := (div_le_iff₀ h.covers.Z_pos).mp (h.aux_le_M hi)
  rw [radius, ← Real.sqrt_mul (X.Z_nn _), mul_comm]
  exact Real.le_sqrt_of_sq_le ((rescaled_norm ha t).le.trans hs)

lemma Balanced.pair_le (h : X.Balanced t) {j : I × I} (hj : j ∈ X.S ×ˢ X.S)
    (ha : ∀ i ∈ X.S, ‖a i‖ = X.p i) :
    ‖X.rescaled t a j.1 * X.rescaled t a j.2‖ ≤ X.Z t * X.pairRadius t j := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp hj
  rw [norm_mul]
  refine (mul_le_mul (h.norm_le h₁ (ha _ h₁)) (h.norm_le h₂ (ha _ h₂)) (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (X.radius_nn _ _))).trans_eq ?_
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (X.Z_nn _), pairRadius]

lemma Covers.recover_pair (h : X.Covers t) {j : I × I} (hj : j ∈ X.S ×ˢ X.S)
    (ha : ∀ i ∈ X.S, ‖a i‖ = X.p i) :
    a j.1 * a j.2 = X.pairRadius t j • (X.rescaled t a j.1 * X.rescaled t a j.2) := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp hj
  rw [h.recover h₁ (ha _ h₁), h.recover h₂ (ha _ h₂), pairRadius, smul_mul_assoc,
    mul_smul_comm, smul_smul]

variable [DecidableEq Γ]

omit [DecidableEq V] in
lemma Grading.common (h : X.Grading k) (z : Γ) :
    ∃ x : Multiset V, x.card ≤ 2*d ∧
      ∀ j ∈ X.fiber k z, X.e j.1 + X.e j.2 = x := by
  rcases (X.fiber k z).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · exact ⟨0, by simp, by simp [he]⟩
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  obtain ⟨h₁, h₂⟩ := mem_product.mp hi
  refine ⟨_, ?_, fun j hj => h.pair j (mem_filter.mp hj).1 i hi
    ((mem_filter.mp hj).2.trans he.symm)⟩
  rw [Multiset.card_add, two_mul]
  exact add_le_add (X.deg _ h₁) (X.deg _ h₂)

lemma Grading.fiber_card (h : X.Grading k) (z : Γ) : (X.fiber k z).card ≤ 2 ^ (2*d) := by
  obtain ⟨x, hx, he⟩ := h.common z
  refine le_trans ?_ ((subs_card x).trans (Nat.pow_le_pow_right (by decide) hx))
  apply card_le_card_of_injOn (fun i => X.e i.1)
  · intro i hi
    apply mem_subs.mpr
    rw [← he i hi]
    exact Multiset.le_add_right _ _
  intro i hi j hj h₁
  have h₂ := (he i hi).trans (he j hj).symm
  rw [show X.e i.1 = X.e j.1 from h₁] at h₂
  exact Prod.ext (X.inj h₁) (X.inj (add_left_cancel h₂))

theorem Balanced.compare (h : X.Balanced t) (hk : X.Grading k)
    (ha : ∀ i ∈ X.S, ‖a i‖ = X.p i) (z : Γ) :
    ‖∑ i ∈ X.fiber k z, X.rescaled t a i.1 * X.rescaled t a i.2‖ ^ 2 ≤
      2 * (2 : ℝ) ^ (2*d) * (X.Z t * ‖∑ i ∈ X.fiber k z, a i.1 * a i.2‖ +
        ∑ i ∈ X.fiber k z, if Splits t (X.e i.1) (X.e i.2) then 0
          else X.q t i.1 * X.q t i.2) := by
  obtain ⟨x, _, he⟩ := hk.common z
  have hh (j : I × I) (hj : j ∈ X.fiber k z) :
      ‖X.rescaled t a j.1 * X.rescaled t a j.2‖ ^ 2 = X.q t j.1 * X.q t j.2 := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_filter.mp hj).1
    rw [norm_mul, mul_pow, rescaled_norm (ha _ h₁), rescaled_norm (ha _ h₂)]
  have hv := compare_fiber (s := X.fiber k z) (r := X.pairRadius t)
    (G := fun i => Splits t (X.e i.1) (X.e i.2))
    (X.Z_nn t) (Real.sqrt_nonneg (t.M x))
    (show ((X.fiber k z).card : ℝ) ≤ 2 ^ (2*d) by exact_mod_cast hk.fiber_card z)
    (fun i hi => ⟨X.pairRadius_nn t i, by
      rw [pairRadius_eq, ← he i hi]
      exact Real.sqrt_le_sqrt (t.super _ _)⟩)
    (fun _ hi => h.covers.recover_pair (mem_filter.mp hi).1 ha)
    (fun _ hi => h.pair_le (mem_filter.mp hi).1 ha)
    (fun i hi hs => by rw [pairRadius_eq, ← he i hi, hs.exact])
  refine hv.trans_eq ?_
  congr 2
  exact sum_congr rfl fun i hi => by rw [hh i hi]

end LogRank.Balance.System
