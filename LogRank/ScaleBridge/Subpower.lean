module
public import LogRank.ScaleBridge.Main
public import LogRank.SongBridge.Total

/-! Uniform subpower bounds for arbitrary real encodings, including rank zero. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open ScaleBalance ScaleNuclear ScaleTransfer ScaleAlgebra Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {α C c ε r : ℝ}

def subconstant (C c ε : ℝ) := exp (C*exp ((log (C/ε)/c)^2) + ε*log 3)

lemma rate_le (hC : 0 < C) (hc : 0 < c) (hε : 0 < ε) (hr : 1 ≤ r) :
    scaleRate C c r ≤ subconstant C c ε * r^ε := by
  let t := log (2+r)
  let u := √(log (2+t))
  have hr' : 0 < r := by linarith
  have ht : 0 ≤ t := log_nonneg (by linarith)
  have hu : 0 ≤ u := sqrt_nonneg _
  have he : exp (u^2) = 2+t := by
    unfold u
    rw [sq_sqrt (log_nonneg (by linarith)),exp_log (by linarith)]
  rw [scaleRate,subconstant,neg_mul,rpow_def_of_pos hr',← exp_add,exp_le_exp]
  change C*t*exp (-(c*u)) ≤ _
  rcases le_total u (log (C/ε)/c) with h|h
  · have h₁ := exp_le_exp.mpr (pow_le_pow_left₀ hu h 2)
    rw [he] at h₁
    have h₂ : exp (-(c*u)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h₃ := mul_le_of_le_one_right (mul_nonneg hC.le ht) h₂
    linarith only [h₃,mul_le_mul_of_nonneg_left (show t ≤ _ from (le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 2)).trans h₁) hC.le,
      mul_nonneg hε.le (log_nonneg (by norm_num : (1:ℝ) ≤ 3)),
      mul_nonneg (log_nonneg hr) hε.le]
  · have h₁ : C*exp (-(c*u)) ≤ ε := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm ε,
        ← div_le_iff₀ hε,← log_le_iff_le_exp (by positivity),mul_comm c]
      exact (div_le_iff₀ hc).mp h
    have h₂ : t ≤ log 3 + log r := by
      rw [← log_mul (by norm_num) hr'.ne']
      exact log_le_log (by positivity) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right h₁ ht,
      mul_le_mul_of_nonneg_left h₂ hε.le,
      mul_pos hC (exp_pos ((log (C/ε)/c)^2))]

theorem subpower (h : ScaleBound) : GeneralSubpower := by
  obtain ⟨C,c,hC,hc,h⟩ := h
  intro ε hε
  refine ⟨subconstant C c ε,exp_pos _,?_⟩
  intro X Y _ _ g hg f r
  rcases Nat.eq_zero_or_pos r with hz|hr
  · exact ⟨0,zero_protocol hg f hz,by rw [Nat.cast_zero]; unfold subconstant; positivity⟩
  obtain ⟨n,hn,hb⟩ := (h g hg f).1
  exact ⟨n,hn,hb.trans (rate_le hC hc hε (Nat.one_le_cast.mpr hr))⟩

theorem subpower_of_model (hA : SquareBound) (hM : ScaleModel.Model α C)
    (hα : 0 < α) (hC : 1 ≤ C) : GeneralSubpower :=
  subpower (of_model hA hM hα hC)

end LogRank.ScaleBridge
