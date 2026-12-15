module
public import LogRank.SolvableSquare.Dual

/-!
# From the polynomial to the two-row experiment

The unit second moment of a single test controls the absolute
mean of the product, even when the two tests share sign draws.
Thus the posterior gap can be paid once, before imposing regularity.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open MonoidRows Entropy.Law
variable {I : Type} [Fintype I] [DecidableEq I]

variable {η : Law (Key P)} {K : ℝ} {D : ℕ} {u : Key P → G → ℂ} {dec : Key P → Key P → Key P}
    {X : I → Key P}
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < η a → size (u a) = 1)

include hu hn

theorem Ready.unit {a : Key P} (ha : Ready η K D u dec X a) (g : G) :
    size (shift g (u a) * charVal (dec a (∑ i, X i))) = 1 := by
  apply shifted_unit (charVal_simple a) (charVal_simple _) _ (hu a) (hn a ha.pos)
  rw [← charVal_add (show a + dec a (∑ i, X i) ≠ bad from fun e => ha.total (ha.add.symm.trans e))]
  exact charVal_simple _

theorem score_bound (K : ℝ) (D : ℕ) (dec : Key P → Key P → Key P) (X : I → Key P)
    (a c : Key P) : |score η K D u dec X a c| ≤ 1 := by
  refine ((uniform G).abs_E_le _).trans ?_
  refine E_le_of_forall_le _ fun g _ => ?_
  refine (abs_E_le _ _).trans ?_
  refine (E_mono _ fun ω _ => polar_eval _ _).trans ?_
  by_cases ha : Ready η K D u dec X a
  · by_cases hc : Ready η K D u dec X c
    · simp only [token,ite_eq_left ha,ite_eq_left hc]
      refine (test_abs_mul_le (row_simple ha.total) _ _ _ _).trans ?_
      rw [ha.unit hu hn g,hc.unit hu hn g,one_mul]
    simp [token,hc]
  simp [token,ha]

omit hu hn in
theorem gap_charge {x y z : ℝ} (h : |z| ≤ 1) :
    x * z ≤ y * z + |y - x| := by
  have ht : |(y-x)*z| ≤ |y-x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  linarith only [(abs_le.mp ht).1]

theorem compare_gap (K : ℝ) (D : ℕ) (dec : Key P → Key P → Key P) {j k : I} (hjk : j ≠ k) :
    squareMean η K D u dec I ≤
      (draw η I).E (fun t => score η K D u dec t.1 (t.2 j) (t.2 k)) +
      (MonoidHeat.walk η (Fintype.card I)).E (gap η (Fintype.card I)) := by
  rw [mean_dual,E_b η hjk (score η K D u dec),
    ← MonoidHeat.E_samples_sum (I:=I),← Law.E_add]
  refine E_mono _ fun X _ => ?_
  rw [gap,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun c _ => gap_charge (score_bound hu hn K D dec X a c)

end LogRank.SolvableSquare
