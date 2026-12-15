module
public import LogRank.TangentFock.Index

/-! Isometric inclusion of the multiplicity basis into the symmetric words. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

lemma word_eq {d e : Fin (n+1)} {x : Fin d.val → W} {y : Fin e.val → W}
    (h : counts x = counts y) : wordVec d x = wordVec e y := by
  apply sub_eq_zero.mp
  rw [← dot_eq_zero,dot_sub_sq]
  simp only [word_gram,h,ite_true]
  ring

def basis (W : Type) [Fintype W] (n : ℕ) : Matrix (Graded W n) (Mono W n) ℝ :=
  Matrix.of fun i x => x.weight⁻¹ * wordVec x.level x.word i

lemma basis_col (x : Mono W n) :
    (basis W n).col x = x.weight⁻¹ • wordVec x.level x.word := rfl

lemma basis_gram (W : Type) [Fintype W] (n : ℕ) :
    (basis W n)ᵀ * basis W n = 1 := by
  ext x y
  rw [gram_dot,basis_col,basis_col,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,word_gram,x.word_counts,y.word_counts,Matrix.one_apply]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl,ite_eq_left rfl,← x.weight_sq]
    have hx := x.weight_pos
    field_simp
  rw [ite_eq_right he,ite_eq_right (fun h : x.exponent = y.exponent => he (Mono.exp_inj h)),mul_zero,mul_zero]

lemma basis_small (W : Type) [Fintype W] (n : ℕ) : Small (basis W n) := by
  intro v
  rw [← quad_gram,basis_gram,quad_one]

omit [Fintype V] in
theorem basis_symmetric (X : Matrix (Mono W n) V ℝ) :
    Symmetric (basis W n * X) := by
  intro d x σ v
  simp only [Matrix.mul_apply,basis,of_apply,word_invariant]

lemma basis_norm (X : Matrix (Mono W n) V ℝ) : fnorm (basis W n * X) = fnorm X := by
  rw [fnorm,hs2_left (basis_gram W n),fnorm]

end LogRank.TangentFock
