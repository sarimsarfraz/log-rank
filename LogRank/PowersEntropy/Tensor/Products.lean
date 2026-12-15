module
public import LogRank.PowersEntropy.Tensor.Reindex

/-! Entrywise tensor operations, allowing unequal finite index types. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I : Type} [Fintype I] {β : I → Type}

def productVec (v : ∀ i, β i → ℝ) : (∀ i, β i) → ℝ := fun x => ∏ i, v i (x i)

def productMat (M : ∀ i, Mat (β i)) : Mat (∀ i, β i) :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

lemma productMat_transpose (M : ∀ i, Mat (β i)) :
    (productMat M)ᵀ = productMat (fun i => (M i)ᵀ) := rfl

section
variable [∀ i, DecidableEq (β i)]

lemma productMat_diag (d : ∀ i, β i → ℝ) :
    productMat (fun i => diagonal (d i)) = diagonal (productVec d) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [productMat,productVec]
  rw [diagonal_apply_ne _ h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

lemma productMat_one : productMat (fun i => (1 : Mat (β i))) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [productMat]
  rw [Matrix.one_apply_ne h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

end

section
variable [DecidableEq I] [∀ i, Fintype (β i)]

lemma productMat_mul (M N : ∀ i, Mat (β i)) :
    productMat M * productMat N = productMat (fun i => M i * N i) := by
  ext x y
  simp only [productMat,Matrix.mul_apply,of_apply,← prod_mul_distrib,Fintype.prod_sum]

lemma productVec_dot (v w : ∀ i, β i → ℝ) :
    productVec v ⬝ᵥ productVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [productVec,dotProduct,← prod_mul_distrib,Fintype.prod_sum]

lemma productMat_mulVec (M : ∀ i, Mat (β i)) (v : ∀ i, β i → ℝ) :
    productMat M *ᵥ productVec v = productVec fun i => M i *ᵥ v i := by
  funext x
  simp only [productMat,productVec,Matrix.mulVec,dotProduct,of_apply,
    ← prod_mul_distrib,Fintype.prod_sum]

lemma quad_product (M : ∀ i, Mat (β i)) (v : ∀ i, β i → ℝ) :
    quad (productMat M) (productVec v) = ∏ i, quad (M i) (v i) := by
  rw [quad,productMat_mulVec,productVec_dot]
  rfl

lemma tensor_E_prod (p : ∀ i, Law (β i)) (f : ∀ i, β i → ℝ) :
    (Law.tensor p).E (productVec f) = ∏ i, (p i).E (f i) := by
  simp only [Law.E,Law.tensor_apply,productVec,← prod_mul_distrib,Fintype.prod_sum]

lemma samples_E_prod {X : Type} [Fintype X] (μ : Law X) (f : I → X → ℝ) :
    (μ.samples I).E (fun x => ∏ i, f i (x i)) = ∏ i, μ.E (f i) :=
  tensor_E_prod (fun _ => μ) f

lemma tensor_E_log (p q : ∀ i, Law (β i)) (h : ∀ i, (p i).AC (q i)) :
    (Law.tensor p).E (fun x => log (Law.tensor q x)) =
      ∑ i, (p i).E (fun x => log (q i x)) := by
  have he : (Law.tensor p).E (fun x => log (Law.tensor q x)) =
      (Law.tensor p).E (fun x => ∑ i, log (q i (x i))) := by
    refine (Law.tensor p).E_congr fun x hx => ?_
    rw [Law.tensor_apply,log_prod (fun i _ => (h i _ (Law.tensor_pos p hx i)).ne')]
  rw [he,Law.E_sum]
  exact sum_congr rfl fun i _ => Law.E_tensor_coord p i (fun x => log (q i x))

end

namespace State

variable [DecidableEq I] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  (d : ∀ i, State (β i)) (ρ : State (∀ i, β i))

def productResolution (h : ρ.A = productMat fun i => (d i).A) :
    Resolution ρ where
  W := productMat fun i => (d i).U
  w := productVec fun i => (d i).eigen
  left := by
    rw [productMat_transpose,productMat_mul]
    simp only [U_left,productMat_one]
  right := by
    rw [productMat_transpose,productMat_mul]
    simp only [U_right,productMat_one]
  decomp := by
    rw [productMat_transpose,← productMat_diag,productMat_mul,productMat_mul]
    simp only [spectral,h]

lemma product_H (h : ρ.A = productMat fun i => (d i).A) :
    ρ.H = ∑ i, (d i).H := by
  rw [(productResolution d ρ h).H_eq]
  exact Law.H_tensor (fun i => (d i).spectrum)

end State
end LogRank.PowersEntropy
