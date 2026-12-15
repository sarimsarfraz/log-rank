module

public import LogRank.GroupFusion.Transport

/-!
When each regular pair has the key of a label, one can use unnormalized
matrix bounds indexed by labels. Their sum controls all row charges.
No key injectivity hypothesis is necessary.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent TensorTest

variable {A M : Type} [Fintype A] [AddCommMonoid M]
  (key : A → M) (regular valid : A → A → Prop) {p w : A → ℝ}

lemma irregularMass_avg (p : A → ℝ) :
    irregularMass p valid = avg p (fun a => avg p (fun b => mark (¬ valid a b))) := by
  simp only [irregularMass, avg, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    by_cases h : valid a b <;> simp [h]

def labelCharge (p w : A → ℝ) : A → A → ℝ :=
  charge key regular p (fun r => ∑ i with key i = r, w i)

lemma labelCharge_nn (hp : IsLaw p) (hw : ∀ i, 0 ≤ w i) (a b : A) :
    0 ≤ labelCharge key regular p w a b :=
  charge_nn key regular hp (fun _ => sum_nonneg fun i _ => hw i) a b

theorem labelCharge_budget (hp : IsLaw p) (hv : ∀ a b, valid a b → regular a b)
    (hw : ∀ i, 0 ≤ w i) (τ : ℝ) :
    (∑ a, ∑ b, p a * p b * rowCost valid (labelCharge key regular p w) τ a b) ≤
      τ * avg p (fun a => avg p (fun b => mark (¬ valid a b))) + ∑ i, w i := by
  rw [← irregularMass_avg valid p]
  refine (charge_budget key regular valid hp hv
    (w := fun r => ∑ i with key i = r, w i) (fun _ => sum_nonneg fun i _ => hw i) τ).trans ?_
  rw [sum_fiberwise_eq_sum_filter univ (pairKeys key) key w]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hw i)

lemma labelCharge_le {a b r : A} (hp : IsLaw p) (hw : ∀ i, 0 ≤ w i)
    (he : key r = key a + key b) {C : ℝ} (hc : C ≤ w r) :
    C / fiberMass key p regular (key a + key b) ≤ labelCharge key regular p w a b :=
  div_le_div_of_nonneg_right (hc.trans
    (single_le_sum (fun i _ => hw i) (mem_filter.mpr ⟨mem_univ r, he⟩)))
    (fiberMass_nn key regular hp _)

lemma Ready.mono {B J : Type} [Fintype B] [Fintype J] {q : B → ℝ}
    {P : Probe J} {H : P.Ω → Prop} {x : P.Ω → ℂ} {T : B → J → ℂ} {α u ρ ρ' : ℝ}
    (h : Ready q P H x T α u ρ) (hc : ρ ≤ ρ') : Ready q P H x T α u ρ' :=
  { h with cancellation := h.cancellation.trans hc }

end LogRank.GroupFusion
