module

public import LogRank.Lift.Words
public import Mathlib.Tactic.GCongr

/-!
# Matrix sampling from a finite population

For a finite family of symmetric contractions, at least half of the ordered
samples with replacement have small empirical operator error. The argument
expands a trace moment and counts the words without singleton positions.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace LogRank.Lift

variable {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α] {k p : ℕ}

section Moment

variable [DecidableEq ι]

/-- A trace moment for a centered family with norms at most two. -/
theorem trace_moment {C : α → Matrix ι ι ℝ} (h0 : ∑ y, C y = 0)
    (hC : ∀ y, OpLE (C y) 2) (hp : 0 < p) (hpk : p ≤ k) :
    ∑ x : Fin k → α, ((∑ j, C (x j)) ^ (2 * p)).trace ≤
      Fintype.card (Fin k → α) * Fintype.card ι * (4 * Real.exp 1 * k * p : ℝ) ^ p := by
  let F := fun (w : Fin (2*p) → Fin k) (x : Fin k → α) ↦
      (word (fun i ↦ C (x (w i)))).trace
  have hz (w : Fin (2*p) → Fin k) (hw : w ∉ shortWords k p) : ∑ x, F w x = 0 := by
    simp only [shortWords, mem_filter, mem_univ, true_and, not_le] at hw
    obtain ⟨i, hi⟩ := exists_singleton_of_large_image hw
    exact singleton_word_zero h0 i hi
  have hb (w : Fin (2*p) → Fin k) (x : Fin k → α) :
      F w x ≤ Fintype.card ι * (2 : ℝ) ^ (2*p) :=
    (word_opLE (fun i ↦ hC (x (w i)))).trace_le (by positivity)
  calc
    _ = ∑ w, ∑ x, F w x := by
      simp only [pow_sum_words, trace_sum, F]
      rw [sum_comm]
    _ = ∑ w ∈ shortWords k p, ∑ x, F w x :=
      (sum_subset (subset_univ _) (fun w _ hw ↦ hz w hw)).symm
    _ ≤ ∑ _w ∈ shortWords k p, ∑ _x : Fin k → α, Fintype.card ι * (2 : ℝ) ^ (2*p) :=
      sum_le_sum fun w _ ↦ sum_le_sum fun x _ ↦ hb w x
    _ = ((shortWords k p).card : ℝ) *
        (Fintype.card (Fin k → α) * (Fintype.card ι * (2 : ℝ) ^ (2*p))) := by
      simp
    _ ≤ (Real.exp 1 * k * p : ℝ) ^ p *
        (Fintype.card (Fin k → α) * (Fintype.card ι * (2 : ℝ) ^ (2*p))) :=
      mul_le_mul_of_nonneg_right (shortWords_real_bound hpk hp) (by positivity)
    _ = _ := by
      rw [pow_mul, show (4 * Real.exp 1 * k * p : ℝ) = 2^2 * (Real.exp 1 * k * p) by ring,
        mul_pow]
      ring

end Moment

/-- Finite counting form of Markov's inequality at probability one half. -/
theorem half_good {β : Type*} [Fintype β] (f : β → ℝ) {b : ℝ}
    (hb : 0 < b) (hf : ∀ x, 0 ≤ f x)
    (hmean : 2 * ∑ x, f x ≤ Fintype.card β * b) :
    Fintype.card β ≤ 2 * (univ.filter (fun x ↦ f x ≤ b)).card := by
  let good := fun x ↦ f x ≤ b
  have hh := sum_filter_add_sum_filter_not univ good f
  have hg : 0 ≤ ∑ x ∈ univ.filter good, f x := sum_nonneg (fun x _ ↦ hf x)
  have hbad : ((univ.filter (fun x ↦ ¬ good x)).card : ℝ) * b ≤
      ∑ x ∈ univ.filter (fun x ↦ ¬ good x), f x := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun x hx ↦ le_of_not_ge (mem_filter.mp hx).2)
  have hc : ((univ.filter good).card : ℝ) +
      ((univ.filter (fun x ↦ ¬ good x)).card : ℝ) = Fintype.card β := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) good).trans card_univ
  have hr : (Fintype.card β : ℝ) ≤ 2 * (univ.filter good).card := by
    apply le_of_mul_le_mul_right _ hb
    linarith [congrArg (· * b) hc]
  exact_mod_cast hr

/-- Numerical condition for the sample size. -/
theorem moment_parameter {r : ℕ} (hr : 2 * (r : ℝ) ≤ 2 ^ p)
    (hp : 0 < p) (hk : 8192 * Real.exp 1 * (p : ℝ) ^ 3 ≤ k) :
    2 * (r : ℝ) * (4 * Real.exp 1 * k * p : ℝ) ^ p ≤
      ((k : ℝ) / (32 * p)) ^ (2 * p) := by
  have hsmall : 2 * (4 * Real.exp 1 * k * p : ℝ) ≤ ((k : ℝ) / (32 * p)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc
      _ = (8192 * Real.exp 1 * (p : ℝ) ^ 3) * k := by ring
      _ ≤ (k : ℝ) * k := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 2 ^ p * (4 * Real.exp 1 * k * p : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ _ := by rw [← mul_pow, pow_mul]; exact pow_le_pow_left₀ (by positivity) hsmall p

/-- At least half of all samples work, including repeated-index samples.
The norm bound is on the unnormalized sum. -/
theorem sample_half (A : α → Matrix ι ι ℝ) (hs : ∀ x, (A x)ᵀ = A x)
    (hc : ∀ x, OpLE (A x) 1) (j : ℕ) (hp : p = 2 ^ j)
    (hr : 2 * (Fintype.card ι : ℝ) ≤ 2 ^ p) (hpk : p ≤ k)
    (hk : 8192 * Real.exp 1 * (p : ℝ) ^ 3 ≤ k) :
    ∃ U : Finset (Fin k → α), Fintype.card (Fin k → α) ≤ 2 * U.card ∧
      ∀ x ∈ U, OpLE (∑ i, (A (x i) - mavg A)) ((k : ℝ) / (32 * p)) := by
  classical
  have hp0 : 0 < p := hp.symm ▸ pow_pos (by decide) _
  have hk0 : 0 < k := hp0.trans_le hpk
  let C := fun x ↦ A x - mavg A
  let B := fun x : Fin k → α ↦ ∑ i, C (x i)
  let F := fun x ↦ (B x ^ (2 * p)).trace
  let t := (k : ℝ) / (32 * p)
  have hB (x) : (B x)ᵀ = B x := by
    simp only [B, C, transpose_sum, transpose_sub, hs, mavg_transpose hs]
  have h0 (x) : 0 ≤ F x := trace_even_nonneg (hB x) _
  have hb : 2 * ∑ x, F x ≤ Fintype.card (Fin k → α) * t ^ (2 * p) := by
    have hm := trace_moment (centered_sum A)
      (fun y ↦ (hc y).sub (OpLE.average hc)) hp0 hpk
    refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    calc
      _ = (Fintype.card (Fin k → α) : ℝ) *
          (2 * (Fintype.card ι : ℝ) * (4 * Real.exp 1 * k * p) ^ p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (moment_parameter hr hp0 hk) (by positivity)
  refine ⟨univ.filter (fun x ↦ F x ≤ t ^ (2*p)), half_good F (by unfold t; positivity) h0 hb,
    fun x hx ↦ ?_⟩
  have hx' : (B x ^ (2 * p)).trace ≤ t ^ (2*p) := (mem_filter.mp hx).2
  rw [hp] at hx'
  exact opLE_of_trace (hB x) j hx'

end LogRank.Lift
