module

public import LogRank.TensorTest.Basic

/-! Second and fourth moments of a Hilbert-space Rademacher sum.
The induction averages a fresh sign at a single coordinate. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

open Parent

variable {I V : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma avg_fourth_sign (x y : V) :
    avg fair (fun b => ‖x + sign b • y‖ ^ 4) ≤
      ‖x‖ ^ 4 + 6 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4 := by
  have hi := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (abs_real_inner_le_norm x y)
  rw [sq_abs, mul_pow] at hi
  rw [avg_fair]
  simp only [sign_true, sign_false, one_smul, neg_smul, ← sub_eq_add_neg,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, norm_add_sq_real, norm_sub_sq_real]
  linarith only [hi]

def signedSum (v : I → V) (s : Finset I) (ω : I → Bool) : V := ∑ i ∈ s, sign (ω i) • v i

omit [Fintype I] in
lemma signedSum_insert (v : I → V) {i : I} {s : Finset I} (hi : i ∉ s) (b : Bool)
    (ω : I → Bool) :
    signedSum v (insert i s) (repl i b ω) = signedSum v s ω + sign b • v i := by
  rw [signedSum, sum_insert hi, repl_at, add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by rw [repl_away (show j ≠ i from fun h => hi (h ▸ hj))]

lemma avg_insert (v : I → V) {i : I} {s : Finset I} (hi : i ∉ s) (F : V → ℝ) :
    avg (iid fair) (fun ω => F (signedSum v (insert i s) ω)) =
      avg (iid fair) (fun ω => avg fair (fun b => F (signedSum v s ω + sign b • v i))) := by
  rw [← avg_repl law_fair i (fun ω => F (signedSum v (insert i s) ω)), avg_comm]
  simp only [signedSum_insert v hi]

lemma sign_moments (v : I → V) (s : Finset I) :
    avg (iid fair) (fun ω => ‖signedSum v s ω‖ ^ 2) = ∑ i ∈ s, ‖v i‖ ^ 2 ∧
    avg (iid fair) (fun ω => ‖signedSum v s ω‖ ^ 4) ≤ 3 * (∑ i ∈ s, ‖v i‖ ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signedSum, avg]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    constructor
    · rw [avg_insert v hi (fun x => ‖x‖ ^ 2)]
      simp only [avg_sq_sign, avg_add, avg_const (law_iid law_fair), ih.1]
      rw [add_comm]
    · rw [avg_insert v hi (fun x => ‖x‖ ^ 4)]
      refine (avg_mono (law_iid law_fair) (fun ω => avg_fourth_sign (signedSum v s ω) (v i))).trans ?_
      rw [avg_add, avg_add, avg_mul, avg_smul, ih.1, avg_const (law_iid law_fair)]
      linarith only [ih.2, sq_nonneg (‖v i‖ ^ 2)]

omit [Fintype I] [DecidableEq I] in
private lemma sign_indicator (D u : ℝ) (hd : 0 ≤ D) :
    16 * D ^ 2 * mark (u < D / 4) + (8 * D) * u ≤ 18 * D ^ 2 + u ^ 2 := by
  by_cases hu : u < D / 4
  · rw [mark_true hu]
    linarith only [mul_le_mul_of_nonneg_left hu.le hd, sq_nonneg u]
  rw [mark_false hu]
  linarith only [sq_nonneg (4 * D - u), sq_nonneg D]

/-- With probability at least 3/16 the squared length is at least
one quarter of the energy. -/
lemma sign_small (v : I → V) (hv : 0 < energy v) :
    avg (iid fair) (fun ω => mark (‖signedSum v univ ω‖ ^ 2 < energy v / 4)) ≤ 13 / 16 := by
  have h := avg_mono (law_iid law_fair)
    (fun ω => sign_indicator (energy v) (‖signedSum v univ ω‖ ^ 2) hv.le)
  rw [avg_add, avg_smul, avg_smul, avg_add, avg_const (law_iid law_fair)] at h
  have h₂ : avg (iid fair) (fun ω => ‖signedSum v univ ω‖ ^ 2) = energy v :=
    (sign_moments v univ).1
  have h₄ : avg (iid fair) (fun ω => (‖signedSum v univ ω‖ ^ 2) ^ 2) ≤ 3 * energy v ^ 2 := by
    simpa only [← pow_mul, energy] using (sign_moments v univ).2
  rw [h₂] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  linarith only [h, h₄]

end LogRank.TensorTest
