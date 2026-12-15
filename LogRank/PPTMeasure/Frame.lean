module
public import LogRank.PPTMeasure.Diagonals

/-! The inverse-power columns are orthogonal with one common squared norm on the right edge. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


lemma scaled_inverse {a : ℂ} (ha : a.re = 1/2) {v : ℝ} (hv : 0 < v) (m : ℝ) :
    inverse v a * ((m * v : ℝ):ℂ) * star (inverse v a) = (m : ℂ) := by
  rw [Complex.star_def,mul_right_comm,Complex.mul_conj,← Complex.sq_norm,
    inverse_right hv ha,← Complex.ofReal_mul]
  congr 1
  field_simp

variable {z a : ℂ} (h : Good μ p G) (hz : z.re = 1/2)
include h hz

lemma frame (ha : a.re = 1/2) (x : X) :
    (col G z x * (reference (p x) a)ᴴ)ᴴ * (col G z x * (reference (p x) a)ᴴ) =
      (μ x : ℂ) • (1 : Mat K) := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (col G z x)ᴴ,columns h hz,reference,diagonal_conjTranspose,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  ext k l
  simp only [Pi.star_apply,scaled_inverse ha (h.positive x _) _,diagonal_apply,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]

lemma frame_mass (ha : a.re = 1/2) (x : X) :
    mass (col G z x * (reference (p x) a)ᴴ * (col G z x)ᴴ) = (μ x)^2 := by
  let A := col G z x
  let B := col G z x * (reference (p x) a)ᴴ
  have hf : Bᴴ * B = (μ x : ℂ) • (1 : Mat K) := frame h hz ha x
  change mass (B * Aᴴ) = _
  rw [mass,hs,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc A,hf,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,trace_smul,
    smul_eq_mul,trace_mul_comm]
  change ((μ x : ℂ) * hs (col G z x) (col G z x)).re = _
  rw [unit_col h hz,← Complex.ofReal_mul,Complex.ofReal_re,sq]

end LogRank.PPT.Measure
