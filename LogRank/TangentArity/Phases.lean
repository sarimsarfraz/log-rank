module
public import LogRank.TangentArity.MatrixStrip

/-! Complex phases of a finite projective measurement. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix ComplexConjugate

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]

def spectralSum (F : Measurement A I) (r : A → ℂ) : Matrix I I ℂ :=
  ∑ j, r j • (F.F j).map Complex.ofReal

def rotation (F : Measurement A I) (c : A → ℝ) (z : ℂ) :=
  spectralSum F (fun j => Complex.exp (z * c j))

variable (F : Measurement A I) (r s : A → ℂ) (c : A → ℝ)

lemma spectralSum_one : spectralSum F (fun _ => 1) = 1 := by
  unfold spectralSum
  simp only [one_smul]
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.map_apply,← Complex.ofReal_sum,← Matrix.sum_apply,F.total]
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

omit [DecidableEq I] in
lemma map_complex_mul {J K : Type} (A : Matrix J I ℝ) (B : Matrix I K ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

lemma spectralSum_mul :
    spectralSum F r * spectralSum F s = spectralSum F (fun a => r a * s a) := by
  rw [spectralSum,spectralSum,spectralSum,Matrix.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,sum_eq_single j]
  · rw [Matrix.smul_mul,Matrix.mul_smul,
      map_complex_mul,F.idem]
    exact smul_smul _ _ _
  · intro k _ hk
    rw [Matrix.smul_mul,Matrix.mul_smul,
      map_complex_mul,F.orth _ _ (Ne.symm hk)]
    simp
  · simp

lemma spectralSum_transpose : (spectralSum F r)ᵀ = spectralSum F r := by
  rw [spectralSum,Matrix.transpose_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul]
  change _ • (F.F j)ᵀ.map Complex.ofReal = _
  rw [F.symm]

lemma spectralSum_conj : (spectralSum F r)ᴴ = spectralSum F (star r) := by
  rw [spectralSum,spectralSum,Matrix.conjTranspose_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul,Pi.star_apply]
  congr 1
  ext i k
  have h : F.F j k i = F.F j i k := congrArg (fun M => M i k) (F.symm j)
  simp [h]

lemma spectralSum_gram (h : ∀ j, ‖r j‖ = 1) :
    (spectralSum F r)ᴴ * spectralSum F r = 1 := by
  rw [spectralSum_conj,spectralSum_mul,← spectralSum_one F]
  congr 1
  funext j
  rw [Pi.star_apply,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,h]
  norm_num

lemma spectralSum_norm (h : ∀ j, ‖r j‖ = 1) (v : I → ℂ) :
    cnorm (spectralSum F r *ᵥ v) = cnorm v := by
  apply (sq_eq_sq₀ (cnorm_nn _) (cnorm_nn _)).mp
  apply Complex.ofReal_injective
  rw [← cnorm_star_mul,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    spectralSum_gram F r h,one_mulVec,cnorm_star_mul]

lemma rotation_strip : OnStrip (rotation F c) := by
  intro i j
  simp only [rotation,spectralSum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Strip.sum _ (fun a => (Strip.exp_line (c a)).mul (Strip.const _)) univ

lemma rotation_zero : rotation F c 0 = 1 := by
  simp only [rotation,zero_mul,Complex.exp_zero,spectralSum_one]

lemma rotation_left {z : ℂ} (h : z.re = 0) (v : I → ℂ) :
    cnorm ((rotation F c z)ᵀ *ᵥ v) = cnorm v := by
  rw [rotation,spectralSum_transpose]
  exact spectralSum_norm _ _ (fun i => by simp [Complex.norm_exp,h]) _

end LogRank.TangentArity

