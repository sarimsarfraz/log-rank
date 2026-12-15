module

public import LogRank.TensorTest.Signs

/-!
Random integer multiples of a fixed vector family. If one vector has
sufficient length, conditioning on every other coefficient leaves at
most one choice hitting a short ball.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

open Parent Fusion

def uniform (j : ℕ) (_ : Fin j) : ℝ := 1 / j

variable {j : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma law_uniform (hj : 0 < j) : IsLaw (uniform j) := by
  refine ⟨fun _ => by unfold uniform; positivity, ?_⟩
  simp only [uniform, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

def grid (w : Fin j → V) (t : Fin j → Fin j) : V := ∑ i, ((t i).val : ℝ) • w i

lemma grid_norm (w : Fin j → V) (t : Fin j → Fin j) :
    ‖grid w t‖ ^ 2 ≤ (j : ℝ) ^ 3 * energy w := by
  calc
    _ ≤ (∑ i, ((t i).val : ℝ) * ‖w i‖) ^ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => by positivity)).mpr
      simpa [grid, norm_smul] using norm_sum_le univ (fun i => ((t i).val : ℝ) • w i)
    _ ≤ (∑ i, ((t i).val : ℝ) ^ 2) * energy w :=
      sum_mul_sq_le_sq_mul_sq univ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (energy_nn _)
      calc
        _ ≤ ∑ _i : Fin j, (j : ℝ) ^ 2 :=
          sum_le_sum fun i _ => by exact_mod_cast Nat.pow_le_pow_left (t i).isLt.le 2
        _ = _ := by simp [pow_succ, mul_comm]

lemma grid_diff (w : Fin j → V) (t : Fin j → Fin j) (i a b : Fin j) :
    grid w (repl i a t) - grid w (repl i b t) = ((a.val : ℝ) - b.val) • w i := by
  unfold grid
  rw [← sum_sub_distrib, Fintype.sum_eq_single i]
  · rw [repl_at, repl_at, sub_smul]
  · intro r hr
    simp [hr]

private lemma grid_gap {a b : Fin j} (h : a ≠ b) : (1 : ℝ) ≤ ((a.val : ℝ) - b.val) ^ 2 := by
  have hn : a.val ≠ b.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hn with h' | h'
  · have h₁ : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h'
    nlinarith only [h₁, sq_nonneg ((b.val : ℝ) - a.val - 1)]
  · have h₁ : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast h'
    nlinarith only [h₁, sq_nonneg ((a.val : ℝ) - b.val - 1)]

private lemma norm_diff_sq (x y : V) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := sq_nonneg ‖x + y‖
  rw [norm_add_sq_real] at h
  rw [norm_sub_sq_real]
  linarith only [h]

lemma grid_unique (w : Fin j → V) (t : Fin j → Fin j) (z : V) (i : Fin j)
    {D : ℝ} (hd : 0 < D) (hi : D / 4 ≤ ‖w i‖ ^ 2) {a b : Fin j}
    (ha : ‖z + grid w (repl i a t)‖ ^ 2 ≤ 1 / 32 * D)
    (hb : ‖z + grid w (repl i b t)‖ ^ 2 ≤ 1 / 32 * D) : a = b := by
  by_contra h
  have hu := norm_diff_sq (z + grid w (repl i a t)) (z + grid w (repl i b t))
  rw [add_sub_add_left_eq_sub, grid_diff, norm_scale_sq] at hu
  have hl := hi.trans (le_mul_of_one_le_left (sq_nonneg _) (grid_gap h))
  linarith only [hu, hl, ha, hb, hd]

lemma grid_hit (hj : 0 < j) (w : Fin j → V) (z : V) (i : Fin j)
    {D : ℝ} (hd : 0 < D) (hi : D / 4 ≤ ‖w i‖ ^ 2) :
    avg (iid (uniform j)) (fun t => mark (‖z + grid w t‖ ^ 2 ≤ 1 / 32 * D)) ≤ 1 / j := by
  rw [← avg_repl (law_uniform hj) i (fun t => mark (‖z + grid w t‖ ^ 2 ≤ 1 / 32 * D)),
    avg_comm]
  refine (avg_mono (law_iid (law_uniform hj)) ?_).trans_eq
    (avg_const (law_iid (law_uniform hj)) (1 / j))
  intro t
  by_cases h : ∃ a, ‖z + grid w (repl i a t)‖ ^ 2 ≤ 1 / 32 * D
  · obtain ⟨a, ha⟩ := h
    exact (avg_mono (law_uniform hj) fun _ =>
      mark_mono (fun hb => grid_unique w t z i hd hi hb ha)).trans_eq
        (avg_mark_eq (uniform j) a)
  · have hh := not_exists.mp h
    simp only [mark_false (hh _), avg_const (law_uniform hj)]
    positivity

end LogRank.TensorTest
