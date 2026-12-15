module
public import LogRank.TangentFock.Step

/-! Pythagorean accounting with exact coefficient one on the previous level. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open TangentAlgebra TangentResidual
variable {T : Matrix (Mono (W ⊕ U) n) V ℝ} {s : ℝ}

lemma fresh_energy (X : Matrix (Mono W n) V ℝ) (ht : (old W U n)ᵀ * T = 0) :
    fnorm (old W U n * X + T)^2 = fnorm X^2 + fnorm T^2 := by
  have he : Tᵀ * old W U n = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose ht
  simp only [fnorm_sq,hs2_tr,transpose_add,Matrix.add_mul,Matrix.mul_add,transpose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (old W U n)ᵀ (old W U n),old_gram,Matrix.one_mul,
    ht,Matrix.mul_zero,← Matrix.mul_assoc Tᵀ (old W U n),he,Matrix.zero_mul,add_zero,zero_add,
    trace_add]

lemma step_energy (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) :
    fnorm (step s X R)^2 ≤ fnorm X^2 + s * fnorm R^2 := by
  have he : (old W U n)ᵀ * (√s • (put W U n * R)) = 0 := by
    rw [Matrix.mul_smul,← Matrix.mul_assoc,old_put,Matrix.zero_mul,smul_zero]
  rw [step,fresh_energy X he,fnorm_scale,mul_pow,sq_abs,sq_sqrt hs]
  gcongr
  · exact fnorm_nn _
  exact fnorm_small_left (put_small _ _ _) _

lemma norm_pair (X Y : Matrix I J ℝ) :
    fnorm (X+Y)^2 ≤ 2 * fnorm X^2 + 2 * fnorm Y^2 := by
  refine (pow_le_pow_left₀ (fnorm_nn _) (fnorm_add _ _) 2).trans ?_
  linarith only [sq_nonneg (fnorm X - fnorm Y)]

lemma step_remainder (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) (ht : (old W U n)ᵀ * T = 0) :
    fnorm (step s X R + s • T)^2 ≤ fnorm X^2 + 2*s*fnorm R^2 + 2*s^2*fnorm T^2 := by
  have he : (old W U n)ᵀ * (√s • (put W U n * R) + s • T) = 0 := by
    rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,old_put,Matrix.mul_smul,ht]
    simp
  rw [step,add_assoc,fresh_energy X he,add_assoc]
  refine add_le_add_right ((norm_pair _ _).trans ?_) _
  rw [fnorm_scale,fnorm_scale,mul_pow,mul_pow,sq_abs,sq_abs,sq_sqrt hs,← mul_assoc,← mul_assoc]
  gcongr
  · exact fnorm_nn _
  exact fnorm_small_left (put_small _ _ _) _

lemma bad_size {P : Mat (V × V)} (hp : Small P) (X : Matrix (Mono W n) V ℝ) :
    fnorm (bad P X) ≤ productBound n * fnorm X ^ 2 := by
  apply (fnorm_small_right hp (sqCoeffs X)).trans
  simp only [sqCoeffs,sq,← fnorm_kron]
  exact op_fnorm_left (product_op _ _) _

lemma quadratic {P : Mat (V × V)} (hp : Small P) (R : Matrix (U × Mono W n) V ℝ)
    (k : ℕ) :
    fnorm (grade k (bad P (put W U n * R))) ≤ productBound n * fnorm R ^ 2 := by
  refine (slice_le _ _ _).trans ((bad_size hp _).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fnorm_nn _)
    (fnorm_small_left (put_small _ _ _) _) 2) (productBound_pos _).le

end LogRank.TangentFock
