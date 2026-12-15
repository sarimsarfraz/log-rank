module
public import LogRank.TangentStates.Ratio

/-! Combining the intermediate and far tails with a single polynomial rate. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D k : ℝ} {m : ℕ}

structure Input {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq ι] {μ : Law X}
    (a : Signal μ ι) (b : Signal μ κ) (D k : ℝ) (m : ℕ) : Prop where
  dim : 1 ≤ D
  kp : 2 ≤ k
  copies : 1 ≤ m
  large : exponent D ≤ log k
  data : (Fintype.card ι : ℝ) ≤ k^D
  aux : (Fintype.card κ : ℝ) ≤ k^(D*m)
  cap : a.ensemble.Cap 2 1 k

lemma exponent_big (hd : 1 ≤ D) : 200 ≤ exponent D := by
  nlinarith only [exponent_large hd,hd,sq_nonneg D]

lemma deg_log (hm : 1 ≤ m) : 1/2 ≤ log (2*(m:ℝ)) :=
  two_log.1.trans (log_le_log (by norm_num)
    (by linarith [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr hm]))

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ}

theorem Input.far (h : Input a b D k m) {t : ℝ} (hf : k^(4*(D+1)) ≤ exp (t/2)) :
    (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state).prob
      (fun p => t < score (a.prod b).ensemble.state (a.independent b).ensemble.state p) ≤
      exp (-t/4) := by
  let R := (a.prod b).ensemble.state
  let Z := (a.independent b).ensemble.state
  have hc := exp_markov (spectralLaw R Z) (fun p => score R Z p / 2) (t/2)
  rw [half_eq (a.ac b)] at hc
  simp only [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)] at hc
  apply le_of_mul_le_mul_right _ (exp_pos (t/2))
  refine hc.trans ((halfMoment_le a b).trans ?_)
  rw [← exp_add]
  apply sqrt_le_iff.mpr
  refine ⟨(exp_pos _).le,h.data.trans ?_⟩
  rw [sq,← exp_add,show -t/4+t/2+(-t/4+t/2) = t/2 by ring]
  exact (rpow_le_rpow_of_exponent_le (by linarith [h.kp]) (by linarith [h.dim] :
    D ≤ 4*(D+1))).trans hf

theorem Input.positive_tail (h : Input a b D k m) {t : ℝ}
    (ht : 2 * exponent D * log (2*(m:ℝ)) ≤ t) :
    (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state).prob
      (fun p => t < score (a.prod b).ensemble.state (a.independent b).ensemble.state p) ≤
      4 * exp (-50 * (t / exponent D)) := by
  have ha := exponent_big h.dim
  have ha' : 0 < exponent D := by linarith
  have ht' : 0 ≤ t := le_trans (mul_nonneg (by positivity)
    (by linarith [deg_log h.copies])) ht
  have h₁ : -t/4 ≤ -50 * (t / exponent D) := by
    rw [← mul_div_assoc,le_div_iff₀ ha']
    nlinarith only [mul_le_mul_of_nonneg_left ha ht']
  rcases le_total (k^(4*(D+1))) (exp (t/2)) with hf|hi
  · exact (h.far hf).trans ((exp_le_exp.mpr h₁).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num)))
  have h₂ : (2*(m:ℝ))^(exponent D) ≤ exp (t/2) := by
    have hm := h.copies
    rw [rpow_def_of_pos (by positivity),exp_le_exp]
    linarith only [ht]
  have hu := (comparison a b h.dim h.kp h.copies h.large h.data h.aux h.cap h₂ hi).tail
    (one_le_exp_iff.mpr (by positivity))
  rw [score_tail (a.ac b),show exp t = exp (t/2)^2 by rw [sq,← exp_add]; congr 1; ring]
  refine hu.trans ?_
  rw [rpow_def_of_pos (exp_pos _),log_exp,rate,div_eq_mul_inv 2 (exp (t/2)),← exp_neg,
    show t/2 * -(100/exponent D) = -50*(t/exponent D) by ring]
  linarith only [exp_le_exp.mpr ((by linarith only [ht'] : -(t/2) ≤ -t/4).trans h₁)]

end LogRank.TangentStates
