module
public import LogRank.ScaleBridge.Degree
public import LogRank.ScaleBridge.Peeling

/-! Simultaneous quantitative hypotheses for a global rectangle budget. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open ScaleBalance ScaleNuclear ScaleTransfer ScaleAlgebra Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {α C c u t T R K : ℝ} {n : ℕ}

lemma large_budget (h : exp (u^2) = 2+t) (hg : 16 * exp (u^2/4) ≤ T) :
    17 ≤ exp T ∧ 2+t ≤ (exp T)^(1/4:ℝ) ∧ 2+t ≤ exp T := by
  have hh := add_one_le_exp (u^2/4)
  have hT : 16 ≤ T := by linarith only [hh,hg,sq_nonneg u]
  have hk : 17 ≤ exp T := by linarith only [hT,add_one_le_exp T]
  have he : 2+t ≤ (exp T)^(1/4:ℝ) := by
    rw [rpow_def_of_pos (exp_pos _),log_exp,← h,exp_le_exp]
    linarith only [hh,hg]
  exact ⟨hk,he,he.trans (by
    rw [rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
    linarith only [hT])⟩

lemma error_budget (hC : 1 ≤ C) (hn : required C n ≤ exp (u^2/4))
    (hg : 16 * exp (u^2/4) ≤ T) :
    1/(exp T)^(1/4:ℝ) ≤ (error n)^2 := by
  have ha := (accuracy_le hC n).trans hn
  have hp := (error_range n).1
  have hq : 0 < (exp T)^(1/4:ℝ) := by positivity
  rw [← log_le_log_iff (by positivity) (by positivity),log_div one_ne_zero hq.ne',
    log_one,log_rpow (exp_pos _),log_exp]
  rw [accuracy,log_div (by norm_num) (by positivity)] at ha
  linarith only [ha,hg,exp_pos (u^2/4),log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

lemma union_budget (hr : 0 < R) (h : 2 + log R ≤ K^(1/4:ℝ)) :
    R * exp (-(K^(1/4:ℝ))) ≤ 1/2 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul,
    ← log_le_iff_le_exp (by positivity),log_mul hr.ne' (by norm_num)]
  linarith only [h,log_two_le]

def budget (C t u : ℝ) : ℝ := exp (t * exp (-(coefficient C * u)))

theorem large_boxes (hA : SquareBound) (hM : ScaleModel.Model α C)
    (hα : 0 < α) (hC : 1 ≤ C) (r : ℕ)
    (ht : t = log (2 + (r:ℝ))) (hu : onset α (coefficient C) ≤ u)
    (he : exp (u^2) = 2+t) :
    17 ≤ budget C t u ∧ 2+t ≤ budget C t u ∧
      Boxes (r+1) (ScaleBalance.charge (budget C t u) (2+(r:ℝ)) + 4) := by
  let c := coefficient C
  let T := t * exp (-(c*u))
  let n := degree α c u
  have ht' : 0 ≤ t := by rw [ht]; exact log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨hc,hc'⟩ := coefficient_range hC
  have hg : 16 * exp (u^2/4) ≤ T := growth hc hc' ((le_max_left _ _).trans hu) he
  have hn : required C n ≤ exp (u^2/4) := degree_cost hα hC hu
  obtain ⟨hK,hb,hK'⟩ := large_budget he hg
  have hd : 2 + (r:ℝ) ≤ ((exp T)^α)^n := by
    have hh := dimension hα ht' c u
    rw [show exp t = 2+(r:ℝ) by rw [ht,exp_log (by positivity)]] at hh
    exact hh
  have hacc : required C n ≤ log (exp T) := by
    rw [log_exp]
    linarith only [hg,hn,exp_pos (u^2/4)]
  refine ⟨hK,hK',?_⟩
  intro X Y _ _ M p q hr hm
  rw [ht] at hb
  exact from_model hA hM (degree_ge _ _ _) (by linarith only [hK]) hd hacc
    (error_budget hC hn hg) (union_budget (by positivity) hb) hm
    (by have hh := Nat.cast_le (α := ℝ) |>.mpr hr; push_cast at hh; linarith) p q

end LogRank.ScaleBridge
