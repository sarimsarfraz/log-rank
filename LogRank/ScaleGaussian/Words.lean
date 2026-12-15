module

public import LogRank.ScaleGaussian.Integral
public import LogRank.ScaleCommon.Spec

/-!
# Gaussian moment matrices for arbitrary finite words
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open MvPolynomial Entropy CubeJets
open scoped Matrix.Norms.Elementwise

variable {L I J W : Type} [Fintype I] [Fintype J] [Fintype W]
  {V : L → Type} (P : ∀ l, V l → MvPolynomial W ℝ)

/-- The actual holomorphic word evaluated at a common Gaussian sample. -/
def word (a : I → L) (z : W → ℂ) (u : ∀ i, V (a i)) : ℂ :=
  ∏ i, aeval z (P (a i) (u i))

/-- The outer product of two words using the same sample. -/
def wordCross (a : I → L) (b : J → L) (z : W → ℂ) :
    Matrix (∀ i, V (a i)) (∀ j, V (b j)) ℂ :=
  Matrix.of fun u v => word P a z u * conj (word P b z v)

def formalWord (a : I → L) (u : ∀ i, V (a i)) : MvPolynomial W ℝ :=
  ∏ i, P (a i) (u i)

omit [Fintype W] in
lemma wordCross_eq (a : I → L) (b : J → L) :
    wordCross P a b = cross (formalWord P a) (formalWord P b) := by
  funext z
  ext u v : 1
  simp only [wordCross,cross,Matrix.of_apply,word,formalWord,map_prod]

variable [DecidableEq I] [DecidableEq J] [∀ l, Fintype (V l)]

lemma word_integrable (a : I → L) (b : J → L) :
    Integrable (wordCross P a b) (law W) := by
  rw [wordCross_eq]
  exact integrable_cross _ _

/-- The full complex expectation is real in every entry, including words
of length zero. The rectangle is indexed by two independent sets of slots. -/
theorem word_integral (a : I → L) (b : J → L) :
    (∫ z, wordCross P a b z ∂law W) =
      (ScaleCommon.predicted P a b).map Complex.ofReal := by
  rw [wordCross_eq,integral_cross]
  rfl

end LogRank.ScaleGaussian
