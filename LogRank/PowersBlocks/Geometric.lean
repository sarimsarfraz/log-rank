module
public import LogRank.PowersBlocks.Clip

/-! Recovering the expected clipped logarithm from the measured
relative entropy. The entropy of the outcome itself is absorbed
using a geometric reference weight. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law

lemma geometric (n : ℕ) : (∑ i : Fin n, exp (-(i.val:ℝ)/2)) ≤ 3 := by
  let t := exp (-(1/2:ℝ))
  have he (i : Fin n) : exp (-(i.val:ℝ)/2) = t^i.val := by
    unfold t
    rw [← exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => t^i)]
  have ht : t ≤ 2/3 := by
    unfold t
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp (1/2)]
  have ht' : 0 ≤ t := (exp_pos _).le
  have hs : 0 ≤ ∑ i ∈ range n, t^i := sum_nonneg fun _ _ => by positivity
  linarith only [geom_sum_mul t n,mul_le_mul_of_nonneg_left ht hs,pow_nonneg ht' n]

lemma upper_log (hU : 0 ≤ U) (l : Outcome U) :
    log (reference l + exp (-U/8)) ≤ 4 - score l := by
  have h : exp (-U/8) ≤ exp (-score l) :=
    exp_le_exp.mpr (by linarith only [score_bound hU l])
  unfold reference
  refine (log_le_log (by positivity) (show 4 * exp (-score l) + exp (-U/8) ≤
    5 * exp (-score l) by linarith only [h])).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

theorem recover_score (p : Law (Outcome U)) (hU : 0 ≤ U) :
    p.E score ≤ 2 * testKL p reference (exp (-U/8)) + 12 := by
  let b (l : Outcome U) := exp (-score l/2)
  have hb : (∑ l, b l) ≤ 3 := geometric _
  have hg := p.gibbs b (fun _ => (exp_pos _).le) (fun _ _ => exp_pos _)
  let f (l : Outcome U) := log (p l / (reference l + exp (-U/8)))
  have hw : p.E score ≤ p.E (fun l => 2 * f l + 2 * (log (b l) - log (p l)) + 8) := by
    refine p.E_mono fun l hl => ?_
    have hp : 0 < reference l + exp (-U/8) := by unfold reference; positivity
    unfold f b
    rw [log_div hl.ne' hp.ne',log_exp]
    linarith only [upper_log hU l]
  rw [E_add,E_add,E_mul_left,E_mul_left,E_const] at hw
  have he : p.E f = testKL p reference (exp (-U/8)) := rfl
  linarith only [hw,hg,hb,he]

end LogRank.PowersBlocks
