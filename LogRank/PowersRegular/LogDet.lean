module

public import LogRank.PowersRegular.Frame

/-!
# Logarithmic determinant inequalities
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

variable {A B T F : Mat ι}

theorem trace_prod_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨S,rfl⟩ := factor_psd hB
  rw [← Matrix.mul_assoc,trace_mul_cycle,← conjTranspose_eq_transpose_of_trivial]
  exact (hA.conjTranspose_mul_mul_same S).trace_nonneg

theorem logdet_trace (hA : A.PosDef) :
    log A.det ≤ A.trace - Fintype.card ι := by
  obtain ⟨O,v,rfl⟩ := Frame.spectral hA.isHermitian
  have hv := (O.pd v).mp hA
  rw [O.logdet _ hv,O.trace]
  simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (fun i _ => log_le_sub_one_of_pos (hv i))

theorem logdet_tangent (hA : A.PosDef) (hF : F.PosDef) :
    log A.det + log F.det ≤ (F * A).trace - Fintype.card ι := by
  obtain ⟨S,he⟩ := factor_psd hF.posSemidef
  have hd : (Sᵀ*A*S).det = A.det * F.det := by
    rw [det_mul,det_mul,← he,det_mul]
    ring
  have hc : (Sᵀ*A*S).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hA.posSemidef.conjTranspose_mul_mul_same _
  have h := logdet_trace (hc.posDef_iff_det_ne_zero.mpr
    (by rw [hd]; exact (mul_pos hA.det_pos hF.det_pos).ne'))
  rw [hd,log_mul hA.det_pos.ne' hF.det_pos.ne',trace_mul_cycle,he] at h
  exact h

theorem logdet_whiten (hA : A.PosDef) (hB : B.PosDef) (hT : T*B*Tᵀ = 1) :
    (T*A*Tᵀ).PosDef ∧ log (T*A*Tᵀ).det = log A.det - log B.det := by
  have he := congrArg Matrix.det hT
  rw [det_mul,det_mul,det_one] at he
  have hd : (T*A*Tᵀ).det * B.det = A.det := by
    rw [det_mul,det_mul]
    calc
      _ = A.det * (T.det * B.det * Tᵀ.det) := by ring
      _ = _ := by rw [he,mul_one]
  have hp : (T*A*Tᵀ).PosDef := by
    have hs : (T*A*Tᵀ).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hA.posSemidef.mul_mul_conjTranspose_same _
    exact hs.posDef_iff_det_ne_zero.mpr (fun hh => by
      rw [hh,zero_mul] at hd
      exact hA.det_pos.ne hd)
  refine ⟨hp,eq_sub_iff_add_eq.mpr ?_⟩
  rw [← log_mul hp.det_pos.ne' hB.det_pos.ne',hd]

theorem logdet_mono (hA : A.PosDef) (hB : B.PosDef) (h : (B-A).PosSemidef) :
    log A.det ≤ log B.det := by
  obtain ⟨T,hT⟩ := whiten hB
  obtain ⟨hp,he⟩ := logdet_whiten hA hB hT
  have hn := (h.mul_mul_conjTranspose_same T).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,hT,
    trace_sub,trace_one] at hn
  linarith only [he,logdet_trace hp,hn]

lemma neg_log_shift {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : |t| ≤ 1/2) :
    -log (1-t*x) ≤ t*x + 2*t^2 := by
  have hu : t*x ≤ 1/2 := (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) ht) hx).trans
    (by linarith only [hx'])
  have hp : 0 < 1-t*x := by linarith only [hu]
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ hp]
  have hs : (t*x)^2 ≤ t^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hx hx')
  nlinarith only [hs,mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

/-- A scalar Taylor bound applied to every eigenvalue, uniform in
the contraction and in the sign of the perturbation. -/
theorem logdet_shift (hF : Contractive F) {t : ℝ} (ht : |t| ≤ 1/2) :
    (1 - t • F).PosDef ∧
    -log (1 - t • F).det ≤ t * F.trace + 2 * Fintype.card ι * t^2 := by
  obtain ⟨O,v,rfl⟩ := Frame.spectral hF.1.isHermitian
  have hv := (O.psd v).mp hF.1
  have hu (i) : v i ≤ 1 := by
    have h := hF.2
    rw [← O.one,O.sub,O.psd] at h
    exact sub_nonneg.mp (h i)
  have hl (i) : 0 < 1-t*v i := by
    have h := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ht) (hv i)
    linarith only [h,hu i]
  rw [← O.one,O.smul,O.sub]
  refine ⟨(O.pd _).mpr hl,?_⟩
  rw [O.logdet _ hl,O.trace,← sum_neg_distrib]
  refine le_trans (sum_le_sum fun i _ => neg_log_shift (hv i) (hu i) ht) ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end LogRank.PowersRegular
