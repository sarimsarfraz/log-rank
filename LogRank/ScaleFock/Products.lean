module

public import LogRank.ScaleFock.Representation

/-!
# Inner products and multiplication of represented polynomials
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

namespace Represents

variable {W : Type} [Fintype W] {a b n : ℕ}
  {p q : MvPolynomial W ℝ}

lemma word_inner (d e : Fin (n+1)) (x : Fin d.val → W) (y : Fin e.val → W) (r s : ℝ) :
    (r • wordVec d x) ⬝ᵥ (s • wordVec e y) =
      inner (monomial (counts x) r) (monomial (counts y) s) := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,word_gram,
    inner_monomial,coeff_monomial]
  by_cases h : counts x = counts y
  · rw [ite_eq_left h,ite_eq_left h.symm]
    ring
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  ring

lemma pairing {v z : Graded W n → ℝ} (h : Represents n p v) (g : Represents n q z) :
    v ⬝ᵥ z = inner p q := by
  induction h with
  | zero => rw [zero_dotProduct,inner_zero]
  | add _ _ ih jh => rw [add_dotProduct,inner_add_left,ih,jh]
  | word d x r =>
    induction g with
    | zero => rw [dotProduct_zero,inner_zero_right]
    | add _ _ ih jh => rw [dotProduct_add,inner_add_right,ih,jh]
    | word e y s => exact word_inner d e x y r s

lemma multiply {v : Graded W a → ℝ} {z : Graded W b → ℝ}
    (h : Represents a p v) (g : Represents b q z) :
    Represents (a+b) (p*q) (ScaleAlgebra.mul W a b *ᵥ prodVec v z) := by
  induction h with
  | zero =>
    rw [zero_mul,show prodVec 0 z = (0 : Graded W a × Graded W b → ℝ) by
      funext i; simp [prodVec],mulVec_zero]
    exact zero
  | @add p₁ p₂ v₁ v₂ _ _ ih jh =>
    rw [_root_.add_mul,show prodVec (v₁+v₂) z = prodVec v₁ z + prodVec v₂ z by
      funext i; simp [prodVec,_root_.add_mul],mulVec_add]
    exact ih.add jh
  | word d x r =>
    induction g with
    | zero =>
      rw [mul_zero,show prodVec (r • wordVec d x) 0 = (0 : Graded W a × Graded W b → ℝ) by
        funext i; simp [prodVec],mulVec_zero]
      exact zero
    | @add q₁ q₂ z₁ z₂ _ _ ih jh =>
      rw [_root_.mul_add,show prodVec (r • wordVec d x) (z₁+z₂) =
          prodVec (r • wordVec d x) z₁ + prodVec (r • wordVec d x) z₂ by
        funext i; simp [prodVec,_root_.mul_add],mulVec_add]
      exact ih.add jh
    | word e y s =>
      rw [monomial_mul_monomial,ScaleAlgebra.prodVec_scale,mulVec_smul,word_mul,
        ← counts_append]
      exact word (addDegree d e) (Fin.append x y) (r*s)

end Represents

#print axioms Represents.pairing
#print axioms Represents.multiply

end LogRank.ScaleFock
