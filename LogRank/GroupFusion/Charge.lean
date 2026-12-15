module

public import LogRank.GroupFusion.PhaseRetention
public import LogRank.GroupFusion.Reference

/-! Charge the conditional means against a sum of unnormalized fiber
norms. Only the finite set of attained keys is summed. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

variable {A M : Type} [Fintype A] [AddCommMonoid M]
  (key : A → M) {p : A → ℝ} (regular valid : A → A → Prop)

def pairKeys (key : A → M) : Finset M :=
  univ.image fun w : A × A => key w.1 + key w.2

lemma mem_pairKeys (a b : A) : key a + key b ∈ pairKeys key :=
  mem_image.mpr ⟨(a, b), mem_univ _, rfl⟩

def irregularMass (p : A → ℝ) (valid : A → A → Prop) : ℝ :=
  ∑ a, ∑ b, if valid a b then 0 else p a * p b

def charge (p : A → ℝ) (w : M → ℝ) (a b : A) : ℝ :=
  w (key a + key b) / fiberMass key p regular (key a + key b)

lemma charge_nn (hp : IsLaw p) {w : M → ℝ} (hw : ∀ r, 0 ≤ w r) (a b : A) :
    0 ≤ charge key regular p w a b :=
  div_nonneg (hw _) (fiberMass_nn key regular hp _)

lemma sum_over_fibers (p : A → ℝ) (F : M → ℝ) :
    (∑ a, ∑ b, if regular a b then p a * p b * F (key a + key b) else 0) =
      ∑ r ∈ pairKeys key, fiberMass key p regular r * F r := by
  simp only [fiberMass, sum_mul]
  rw [sum_comm (s := pairKeys key)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := pairKeys key)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single_of_mem (key a + key b) (mem_pairKeys key a b)]
  · by_cases h : regular a b <;> simp [fiberWeight, h]
  intro r _ hr
  simp [fiberWeight, Ne.symm hr]

/-- A regular fiber costing `w(r)` divided by its mass contributes at
most `w(r)`. Invalid incoming pairs are charged separately, even when
regularity on the ambient group is insufficient for the current step. -/
theorem charge_budget (hp : IsLaw p) (hv : ∀ a b, valid a b → regular a b)
    {w : M → ℝ} (hw : ∀ r, 0 ≤ w r) (τ : ℝ) :
    (∑ a, ∑ b, p a * p b * rowCost valid (charge key regular p w) τ a b) ≤
      τ * irregularMass p valid + ∑ r ∈ pairKeys key, w r := by
  let F := fun r => w r / fiberMass key p regular r
  calc
    _ ≤ τ * irregularMass p valid +
        ∑ a, ∑ b, if regular a b then p a * p b * F (key a + key b) else 0 := by
      simp only [irregularMass, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases ha : valid a b
      · simp [ha, hv a b ha, rowCost, charge, F]
      simp only [rowCost, ite_eq_right ha, mul_comm (p a * p b) τ]
      apply le_add_of_nonneg_right
      split
      · exact mul_nonneg (mul_nonneg (hp.1 _) (hp.1 _)) (charge_nn key regular hp hw a b)
      exact le_rfl
    _ ≤ _ := by
      rw [sum_over_fibers key regular p F]
      refine add_le_add le_rfl (sum_le_sum ?_)
      intro r _
      by_cases hm : fiberMass key p regular r = 0
      · rw [hm, zero_mul]
        exact hw _
      exact (mul_div_cancel₀ _ hm).le

end LogRank.GroupFusion
