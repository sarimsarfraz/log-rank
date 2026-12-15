module
public import LogRank.TangentArity.Adjoint

/-!
# Clipping a coefficient by spectral truncation of its Gram

The mean Gram is bounded after correction. On the high projection, at
least half of the observed trace is charged to the deviation. This only
uses Hilbert--Schmidt Cauchy--Schwarz with one test matrix.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I]
  {H : Mat I} {A : Matrix Z I ℝ} {δ L R : ℝ}

omit [DecidableEq I] in
lemma small_trace {Δ Q : Mat I} (h : hs2 Δ ≤ Fintype.card I * δ^4) (hq : Op Q 1) :
    (Δ*Q).trace ≤ Fintype.card I * δ^2 := by
  have hh := hs2_cs Δᵀ Q
  rw [transpose_transpose,hs2_transpose] at hh
  apply le_of_sq_le_sq _ (by positivity)
  have he : hs2 Q ≤ Fintype.card I := by simpa using hq.hs_bound
  exact hh.trans ((mul_le_mul h he (hs2_nn _) (by positivity)).trans_eq (by ring))

theorem clip_gram (h : hs2 (Aᵀ*A-H) ≤ Fintype.card I * δ^4)
    (hh : Dom H (L • (1:Mat I))) (hl : 0 ≤ L) (hr : 0 ≤ R) (hlr : 2*L ≤ R^2) :
    ∃ B : Matrix Z I ℝ, Op B R ∧ hs2 (A-B) ≤ 2*Fintype.card I*δ^2 := by
  let J := High.make (gram_psd A) (by positivity : 0 ≤ 2*L)
  refine ⟨A*(1-J.Q),op_of_gram ?_ hr hlr,?_⟩
  · rw [transpose_mul,transpose_sub,transpose_one,J.symm,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Aᵀ]
    exact J.upper
  · have hj : J.Q.PosSemidef := by
      simpa only [J.symm,J.square] using gram_psd J.Q
    have hl := J.lower.pair hj
    rw [Matrix.smul_mul,J.square,trace_smul,smul_eq_mul] at hl
    have hu := hh.pair hj
    rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul] at hu
    have he := small_trace h J.op
    rw [Matrix.sub_mul,trace_sub] at he
    rw [Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel,hs2_tr,transpose_mul,J.symm,
      ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,J.square,Matrix.mul_assoc,trace_mul_comm]
    linarith only [hl,hu,he]

theorem corrected (h : hs2 (Aᵀ*A-H) ≤ Fintype.card I * δ^4)
    {M : Mat I} (hm : Op M 1) (hh : Dom (Mᵀ * H * M) (L • (1:Mat I)))
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hlr : 2*L ≤ R^2) :
    ∃ B : Matrix Z I ℝ, Op B R ∧ hs2 (A*M-B) ≤ 2*Fintype.card I*δ^2 := by
  refine clip_gram ?_ hh hl hr hlr
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᵀ,← Matrix.sub_mul,
    ← Matrix.mul_sub]
  have hi := hm.hs_right (Mᵀ*(Aᵀ*A-H))
  have hj := hm.transpose.hs_left (Aᵀ*A-H)
  rw [one_pow,one_mul] at hi hj
  exact hi.trans (hj.trans h)

end LogRank.TangentArity.Cut
