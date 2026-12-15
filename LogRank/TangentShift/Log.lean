module
public import LogRank.TangentShift.Cross

/-! A bounded logarithm as a dual test, with dimensions down to one. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {ρ η : State I} {t : ℝ}

lemma cost_self (η : State I) : -η.H ≤ (η.A * boundedLog η).trace := by
  let e := frame η.psd.isHermitian
  have he : e.op η.eigen = η.A := η.spectral
  rw [← he,show boundedLog η = e.op (fun i => log (regular η i)) by rfl,
    e.op_mul,e.op_trace,State.H,neg_neg]
  refine sum_le_sum fun i _ => ?_
  rcases (η.eigen_nonneg i).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (log_le_log h (le_max_left _ _)) h.le

lemma log_bound (η : State I) (i : I) :
    |log (regular η i)| ≤ log (Fintype.card I:ℝ) := by
  have hh := card_one η
  have ht : regular η i ≤ 1 := max_le (η.spectrum.le_one i) (inv_le_one_of_one_le₀ hh)
  have hd := log_le_log (inv_pos.mpr (zero_lt_one.trans_le hh))
    (show (Fintype.card I:ℝ)⁻¹ ≤ regular η i from le_max_right _ _)
  rw [log_inv] at hd
  exact abs_le.mpr ⟨hd,(log_nonpos (regular_pos η i).le ht).trans (log_nonneg hh)⟩

lemma boundedLog_op (η : State I) : Op (boundedLog η) (log (Fintype.card I:ℝ)) := by
  let e := frame η.psd.isHermitian
  let r := log (Fintype.card I:ℝ)
  have hr : 0 ≤ r := log_nonneg (card_one η)
  have hu : Dom ((boundedLog η)ᵀ * boundedLog η) (r^2 • (1 : Mat I)) := by
    rw [show boundedLog η = e.op (fun i => log (regular η i)) by rfl,
      e.op_symm,e.op_mul,← e.op_one,e.op_scale]
    apply e.op_dom
    intro i
    rw [mul_one,← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (log_bound η i) _
  refine ⟨hr,fun v => le_of_sq_le_sq ?_ (mul_nonneg hr (vnorm_nn _))⟩
  have hh := hu v
  rw [quad_gram,quad_smul,quad_one] at hh
  rw [vnorm_sq,mul_pow,vnorm_sq]
  exact hh

lemma log_test (η : State I) (A : Mat I) :
    (A * boundedLog η).trace ≤ log (Fintype.card I:ℝ) * nuclear A := by
  let r := log (Fintype.card I:ℝ)
  have h : Op (boundedLog η)ᵀ r := (boundedLog_op η).transpose
  rcases h.nn.eq_or_lt with he|hp
  · have hz : boundedLog η = 0 := by
      have hh := boundedLog_op η
      ext i j
      have hv := hh.apply (Pi.single j 1)
      rw [← show (0:ℝ) = log (Fintype.card I:ℝ) from he,zero_mul] at hv
      have ht := vnorm_eq_zero.mp (hv.antisymm (vnorm_nn _))
      simpa using congrFun ht i
    rw [hz,Matrix.mul_zero,trace_zero,← show (0:ℝ) = log (Fintype.card I:ℝ) from he,zero_mul]
  · have hh := h.scale (inv_nonneg.mpr hp.le)
    rw [inv_mul_cancel₀ hp.ne'] at hh
    have hu := (le_abs_self _).trans (ScaleNuclear.dual A hh.small)
    rw [ip_comm,ip_scale,ip_comm,ip_flip,transpose_transpose,inv_mul_le_iff₀ hp] at hu
    exact hu

lemma entropy_diff (h : nuclear (ρ.A - η.A) ≤ t) :
    ρ.H - η.H ≤ 1 + t * log (Fintype.card I:ℝ) := by
  rw [ScaleNuclear.sub_comm] at h
  have hh := (log_test η (η.A - ρ.A)).trans
    (mul_le_mul_of_nonneg_left h (log_nonneg (card_one η)))
  rw [Matrix.sub_mul,trace_sub] at hh
  linarith only [cross ρ η,cost_self η,hh]

theorem entropy_abs (h : nuclear (ρ.A - η.A) ≤ t) :
    |ρ.H - η.H| ≤ 1 + t * log (Fintype.card I:ℝ) := by
  refine abs_sub_le_iff.mpr ⟨entropy_diff h, entropy_diff ?_⟩
  rwa [ScaleNuclear.sub_comm]

theorem entropy : EntropyChange := by
  intro I _ _ ρ η t h ht _
  refine (entropy_abs h).trans ?_
  linarith only [mul_nonneg ht (log_nonneg (card_one η))]

end LogRank.TangentShift
