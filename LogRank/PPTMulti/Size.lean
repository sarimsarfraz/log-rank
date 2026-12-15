module
public import LogRank.PPTMulti.Spec

/-! Dimension and sampling fractions, including the case of an empty family. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Multi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample Mirror

variable {X A : Type} {B S R U V : X → Type}
variable [Fintype X] [Fintype A] [∀ j, Fintype (B j)] [∀ j, Fintype (R j)]
  [∀ j, Fintype (S j)] [∀ j, Fintype (U j)] [∀ j, Fintype (V j)]

lemma fraction_nn (R S : X → Type) [∀ j, Fintype (R j)] [∀ j, Fintype (S j)] :
    0 ≤ fraction R S := sum_nonneg fun _ _ => by positivity

variable [Nonempty A] [∀ j, Nonempty (B j)]

omit [Fintype X] in
lemma half_log (j : X) :
    1/2 ≤ log (2 * Fintype.card (B j):ℝ) := by
  have hi : (1:ℝ) ≤ Fintype.card (B j) := by exact_mod_cast Fintype.card_pos
  have h : 1/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  exact h.trans (log_le_log (by norm_num) (by linarith only [hi]))

lemma budget_nn (A : Type) (B R : X → Type) [Fintype A] [Nonempty A] [∀ j, Fintype (B j)]
    [∀ j, Nonempty (B j)] [∀ j, Fintype (R j)] : 0 ≤ budget A B R :=
  add_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos))
    (sum_nonneg fun j _ => mul_nonneg (by positivity) ((by norm_num : (0:ℝ) ≤ 1/2).trans
      (half_log (B := B) j)))

lemma per_group (j : X) : (Fintype.card (R j):ℝ) ≤ 2 * budget A B R := by
  let f (i : X) := (Fintype.card (R i):ℝ) * log (2 * Fintype.card (B i):ℝ)
  have hi : (Fintype.card (R j):ℝ) * (1/2) ≤ f j :=
    mul_le_mul_of_nonneg_left (half_log j) (by positivity)
  have hs : f j ≤ ∑ i, f i := single_le_sum (f := f)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) ((by norm_num : (0:ℝ) ≤ 1/2).trans
      (half_log (B := B) i))) (mem_univ j)
  have ha : 0 ≤ log (Fintype.card A:ℝ) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  unfold budget
  linarith only [hi,hs,ha]

variable [∀ j, Nonempty (R j)] [∀ j, Nonempty (S j)]

lemma room (h : budget A B R * fraction R S ≤ 1/8) (j : X) :
    Fintype.card (R j) ≤ (3*Fintype.card (S j)+3)/4 := by
  have h₁ : (Fintype.card (R j):ℝ) / Fintype.card (S j) ≤ fraction R S :=
    single_le_sum (f := fun i => (Fintype.card (R i):ℝ) / Fintype.card (S i))
      (fun _ _ => by positivity) (mem_univ j)
  have h₂ : (1:ℝ) ≤ 2 * budget A B R :=
    (show (1:ℝ) ≤ Fintype.card (R j) by exact_mod_cast Fintype.card_pos).trans (per_group j)
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (by positivity)
  have h₄ : (Fintype.card (R j):ℝ) / Fintype.card (S j) ≤ 1/4 := by
    linarith only [h₃,h]
  rw [div_le_iff₀ (by positivity)] at h₄
  have he : 4 * Fintype.card (R j) ≤ Fintype.card (S j) := by
    exact_mod_cast (show 4 * (Fintype.card (R j):ℝ) ≤ Fintype.card (S j) by linarith only [h₄])
  omega

end LogRank.PPT.Multi
