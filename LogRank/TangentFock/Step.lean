module
public import LogRank.TangentFock.Project
public import LogRank.TangentFock.Attach
public import LogRank.TangentFock.Mix

/-! The coefficient update and its projected square, including the quadratic remainder. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

variable {X : Matrix (Mono W n) V ℝ} {R : Matrix (U × Mono W n) V ℝ} {s : ℝ}

def step (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) :=
  old W U n * X + √s • (put W U n * R)

def firstOrder (P : Mat (V × V)) (X : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) :=
  bundle fun u => product W n n * (face R u ⊗ₖ X) * P + product W n n * (X ⊗ₖ face R u) * P

omit [Fintype V] in
theorem step_pull (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) :
    (old W U n)ᵀ * step s X R = X := by
  rw [step,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,old_gram,← Matrix.mul_assoc,
    old_put,Matrix.one_mul,Matrix.zero_mul,smul_zero,add_zero]

omit [Fintype V] in
theorem step_gram (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ) (hr : Short R) :
    (step s X R)ᵀ * step s X R = Xᵀ * X + s • (Rᵀ * R) := by
  have he : (put W U n)ᵀ * old W U n = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using
      congrArg Matrix.transpose (old_put W U n)
  have hu : (put W U n)ᵀ * step s X R = √s • R := by
    rw [step,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,he,← Matrix.mul_assoc,hr.gram]
    simp
  conv_lhs => lhs; arg 1; unfold step
  rw [transpose_add,transpose_smul,transpose_mul,transpose_mul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_assoc,step_pull,Matrix.mul_assoc,hu,Matrix.mul_smul,
    smul_smul,mul_self_sqrt hs]

omit [Fintype V] in
lemma step_bottom (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) :
    grade 0 (step s X R) = old W U n * grade 0 X := by
  rw [step,grade,slice_add,slice_smul,← grade,← grade,grade_old,grade_put_zero,smul_zero,add_zero]

omit [Fintype V] in
lemma step_succ (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) (j : ℕ) :
    grade (j+1) (step s X R) = step s (grade (j+1) X) (part j R) := by
  rw [step,grade,slice_add,slice_smul,← grade,← grade,grade_old,grade_put,step]

lemma bad_old (P : Mat (V × V)) (U : Type) [Fintype U] (X : Matrix (Mono W n) V ℝ) :
    bad P (old W U n * X) = old W U (n+n) * bad P X := by
  rw [bad,sqCoeffs,mul_kronecker_mul,← Matrix.mul_assoc,product_old,
    Matrix.mul_assoc,Matrix.mul_assoc,bad,sqCoeffs,Matrix.mul_assoc]

lemma fresh_bad (P : Mat (V × V)) (R : Matrix (U × Mono W n) V ℝ) :
    (old W U (n+n))ᵀ * bad P (put W U n * R) = 0 := by
  rw [bad,sqCoeffs,mul_kronecker_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    product_both,Matrix.zero_mul,Matrix.zero_mul]

theorem bad_step (P : Mat (V × V)) (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ)
    (hr : Short R) :
    bad P (step s X R) = step s (bad P X) (firstOrder P X R) + s • bad P (put W U n * R) := by
  rw [step,step,firstOrder,bundle_add,bundle_right,bundle_right,bad,sqCoeffs]
  simp only [add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    attach_left _ hr,attach_right _ hr]
  have he := bad_old P U X
  unfold bad sqCoeffs at he ⊢
  rw [he]
  simp only [Matrix.mul_assoc,smul_add,smul_smul,mul_self_sqrt hs]
  abel

end LogRank.TangentFock
