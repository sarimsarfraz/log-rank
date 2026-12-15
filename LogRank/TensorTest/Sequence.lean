module

public import LogRank.TensorTest.Block
public import LogRank.TensorTest.Combine

/-! A single sequence of finite probes works simultaneously for all
fixed error tolerances. The first `j` blocks stay present at every later
stage, so their scale and their small-ball estimate do not deteriorate. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Filter Topology

namespace LogRank.TensorTest

open Parent Fusion

variable {I : Type} [Fintype I] {P : Probe I} {δ δ' ε ε' C D : ℝ} {j n : ℕ}

lemma Bounded.mono (h : Bounded P C) (hc : C ≤ D) : Bounded P D := by
  intro V _ _ v
  exact (h V v).trans (mul_le_mul_of_nonneg_right hc (energy_nn _))

lemma Small.mono (h : Small P δ ε) (hδ : δ' ≤ δ) (hε : ε ≤ ε') : Small P δ' ε' := by
  intro V _ _ v hv
  refine (avg_mono P.law ?_).trans ((h V v hv).trans hε)
  intro ω
  exact mark_mono fun hs => hs.trans (mul_le_mul_of_nonneg_right hδ hv.le)

lemma Good.mono (h : Good P δ ε) (hδ : δ' ≤ δ) (hε : ε ≤ ε') : Good P δ' ε' :=
  ⟨h.bounded, h.small.mono hδ hε⟩

def scale (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j / (j : ℝ) ^ 2

def threshold (j : ℕ) : ℝ := scale j ^ 2 * (1 / 32)

lemma scale_pos (hj : 0 < j) : 0 < scale j := by unfold scale; positivity

lemma threshold_pos (hj : 0 < j) : 0 < threshold j :=
  mul_pos (sq_pos_of_pos (scale_pos hj)) (by norm_num)

lemma threshold_le (hj : 0 < j) : threshold j ≤ 1 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hs : scale j ≤ 1 := by
    apply div_le_one_of_le₀ _ (sq_nonneg _)
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (one_le_pow₀ hj')
  exact (mul_le_of_le_one_right (sq_nonneg _) (by norm_num)).trans
    (pow_le_one₀ (scale_pos hj).le hs)

lemma scale_cost (hj : 0 < j) :
    scale j ^ 2 * (j : ℝ) ^ 4 ≤ (1 / 2 : ℝ) ^ j := by
  have h : 0 < (j : ℝ) := by positivity
  have he : scale j ^ 2 * (j : ℝ) ^ 4 = ((1 / 2 : ℝ) ^ j) ^ 2 := by
    unfold scale
    rw [div_pow, ← pow_mul (j : ℝ), div_mul_cancel₀ _ (pow_ne_zero _ h.ne')]
  rw [he, ← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

def probes (I : Type) [Fintype I] [DecidableEq I] : ℕ → Probe I
  | 0 => zeroProbe I
  | n + 1 => combine (probes I n) (block I (Nat.succ_pos n)) (scale (n + 1))

lemma probes_bound (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Bounded (probes I n) (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simpa [probes] using zero_bounded I
  | succ n ih =>
    rw [probes]
    apply (ih.combine (block_bounded I (Nat.succ_pos n)) _).mono
    have h := scale_cost (Nat.succ_pos n)
    rw [pow_succ _ n] at h ⊢
    linarith only [h]

lemma probes_thin (I : Type) [Fintype I] [DecidableEq I] (hj : 0 < j) (hn : j ≤ n) :
    Thin (probes I n) (threshold j) (err j) := by
  induction n, hn using Nat.le_induction with
  | base =>
    cases j with
    | zero => omega
    | succ j =>
      rw [probes]
      exact (block_thin I hj).combine_right _ (scale_pos hj).ne'
  | succ n _ ih =>
    rw [probes]
    exact ih.combine_left _ _

lemma probes_good (I : Type) [Fintype I] [DecidableEq I] (hj : 0 < j) (hn : j ≤ n) :
    Good (probes I n) (threshold j) (err j) :=
  ⟨(probes_bound I n).mono (sub_le_self _ (by positivity)), (probes_thin I hj hn).small⟩

lemma err_tendsto : Tendsto err atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 13 / 16 by norm_num) (by norm_num)
  unfold err
  simpa only [zero_add] using h.add tendsto_one_div_atTop_nhds_zero_nat

lemma choose_block (k : ℕ) (hε : 0 < ε) : ∃ j : ℕ, 0 < j ∧ (k : ℝ) * err j ≤ ε := by
  have h : Tendsto (fun j => (k : ℝ) * err j) atTop (𝓝 0) := by
    simpa only [mul_zero] using err_tendsto.const_mul (k : ℝ)
  exact ((eventually_gt_atTop 0).and (h.eventually (ge_mem_nhds hε))).exists

end LogRank.TensorTest
