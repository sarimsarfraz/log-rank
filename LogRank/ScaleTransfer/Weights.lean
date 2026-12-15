module

public import LogRank.ScaleTransfer.Counts
public import LogRank.ScaleTransfer.Common
public import LogRank.Entropy.Gibbs

/-!
# Logarithmic potential for a finite list of nonnegative weights

Entropy controls the gap between the best exponent and the expected
exponent. Halving weights on a set of positive probability reduces the
logarithm of the sum by at least half that probability.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


structure Weights (I : Type) where
  val : I → ℝ
  nn : ∀ i, 0 ≤ val i
  positive : ∃ i, 0 < val i

namespace Weights

variable {I : Type} [Fintype I] (w : Weights I)

def total := ∑ i, w.val i

lemma le_total (i : I) : w.val i ≤ w.total :=
  single_le_sum (fun j _ => w.nn j) (mem_univ i)

lemma total_pos : 0 < w.total := by
  obtain ⟨i,hi⟩ := w.positive
  exact hi.trans_le (w.le_total _)

def potential := log w.total

def law : Law I where
  mass i := w.val i / w.total
  nn i := div_nonneg (w.nn _) w.total_pos.le
  total := by rw [← sum_div]; exact div_self w.total_pos.ne'

lemma law_pos (i : I) : 0 < w.law i ↔ 0 < w.val i :=
  div_pos_iff_of_pos_right w.total_pos

lemma lower (i : I) (hi : 0 < w.val i) : log (w.val i) ≤ w.potential :=
  log_le_log hi (w.le_total _)

lemma entropy : w.potential = w.law.E (fun i => log (w.val i)) + w.law.H := by
  have he : w.law.E (fun i => log (w.law i)) =
      w.law.E (fun i => log (w.val i) - w.potential) := by
    refine w.law.E_congr fun i hi => ?_
    exact log_div ((w.law_pos _).mp hi).ne' w.total_pos.ne'
  rw [Law.E_log,Law.E_sub,Law.E_const] at he
  linarith only [he]

lemma upper {f : I → ℝ} (h : ∀ i, 0 < w.val i → log (w.val i) ≤ f i) :
    w.potential ≤ w.law.E f + logCard I := by
  obtain ⟨i,_⟩ := w.positive
  have hI : Nonempty I := ⟨i⟩
  have hh := w.law.H_le_log_card univ (fun i _ => mem_univ i)
  rw [card_univ] at hh
  rw [w.entropy]
  exact add_le_add (w.law.E_mono fun i hi => h i ((w.law_pos _).mp hi))
    (hh.trans card_log)

lemma upper_const {b : ℝ} (h : ∀ i, 0 < w.val i → log (w.val i) ≤ b) :
    w.potential ≤ b + logCard I := by
  simpa only [Law.E_const] using w.upper (f := fun _ => b) h

variable {w} {v : Weights I} {P : I → Prop}

lemma mono (h : ∀ i, v.val i ≤ w.val i) : v.potential ≤ w.potential :=
  log_le_log v.total_pos (sum_le_sum fun i _ => h i)

lemma halve (h : ∀ i, v.val i ≤ w.val i) (he : ∀ i, P i → 2*v.val i ≤ w.val i) :
    v.potential + w.law.prob P/2 ≤ w.potential := by
  have hc : ∀ i, 2*(v.val i/w.total) + (if P i then w.law i else 0) ≤ 2*w.law i := by
    intro i
    change _ + (if P i then w.val i/w.total else 0) ≤ 2*(w.val i/w.total)
    split
    next hi =>
      rw [← mul_div_assoc,← add_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [he i hi]) w.total_pos.le
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h i) w.total_pos.le)
      (by norm_num)
  have hb := sum_le_sum (s := univ) (fun i _ => hc i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,Law.total,← sum_div] at hb
  change 2*(v.total/w.total) + w.law.prob P ≤ 2*1 at hb
  have hl := log_le_sub_one_of_pos (div_pos v.total_pos w.total_pos)
  rw [log_div v.total_pos.ne' w.total_pos.ne'] at hl
  unfold potential
  linarith only [hb,hl]

end Weights

end LogRank.ScaleTransfer.Coord
