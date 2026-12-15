module

public import LogRank.GroupTests.Data
public import LogRank.GroupFusion.ChargeLabels
public import LogRank.GroupEntropy.Independence

/-! Incoming pairs must have full joint image on the current subgroup.
This incurs just one additional error term under the reference product law. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupTests

open GroupEntropy GroupFusion Parent

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {P : Table G A} {p : A → ℝ} (D : Data P p)

def Data.eligible (H : Subgroup G) (a b : A) : Prop :=
  D.regular a b ∧ P.PairFull H a b

lemma Data.cost_avg :
    D.cost = avg p (fun a => avg p (fun b =>
      mark (¬ D.regular a b) + ‖D.mean a b‖ ^ 2)) := by
  simp only [Data.cost, irregularMass_avg, avg, mul_sum, mul_assoc, mul_add, sum_add_distrib]

private lemma rowCost_le (H : Subgroup G) {τ : ℝ} (hτ : 0 ≤ τ) (a b : A) :
    rowCost (D.eligible H) (fun a b => ‖D.mean a b‖ ^ 2) τ a b ≤
      (1 + τ) * (mark (¬ D.regular a b) + ‖D.mean a b‖ ^ 2 + mark (¬ P.PairFull H a b)) := by
  have h := sq_nonneg ‖D.mean a b‖
  by_cases hr : D.regular a b <;> by_cases hf : P.PairFull H a b <;>
    simp [rowCost, Data.eligible, hr, hf] <;>
    linarith only [h, hτ, mul_nonneg hτ h]

lemma Data.budget (H : Subgroup G) (hp : IsLaw p) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ a, ∑ b, p a * p b *
      rowCost (D.eligible H) (fun a b => ‖D.mean a b‖ ^ 2) τ a b) ≤
      (1 + τ) * (D.cost + avg p (fun a => avg p (fun b => mark (¬ P.PairFull H a b)))) := by
  have h := Fusion.avg₂_mono hp hp (rowCost_le D H hτ)
  rw [D.cost_avg]
  simp only [avg_smul, avg_add] at h ⊢
  simpa only [avg, mul_sum, mul_assoc] using h

lemma Data.budget_small (H : Subgroup G) (hp : IsLaw p) {τ ε : ℝ} (hτ : 0 ≤ τ)
    (hc : D.cost ≤ ε / (2 * (1 + τ)))
    (hf : avg p (fun a => avg p (fun b => mark (¬ P.PairFull H a b))) ≤ ε / (2 * (1 + τ))) :
    (∑ a, ∑ b, p a * p b *
      rowCost (D.eligible H) (fun a b => ‖D.mean a b‖ ^ 2) τ a b) ≤ ε := by
  refine (D.budget H hp hτ).trans ?_
  have h : 0 < 2 * (1 + τ) := by positivity
  linarith only [(le_div_iff₀ h).mp hc, (le_div_iff₀ h).mp hf]

end LogRank.GroupTests
