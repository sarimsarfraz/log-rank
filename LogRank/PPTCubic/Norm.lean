module
public import LogRank.PPTCubic.Spec

/-!
# Bounds for rectangular actions and their adjoints
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {B C : ℝ}

lemma energy (w : I → ℂ) : star w ⬝ᵥ w = ↑(∑ i, ‖w i‖^2) := by
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.ofReal_sum,
    Complex.sq_norm,← Complex.mul_conj,mul_comm]

lemma pull (D : Matrix I J ℂ) (x : I → ℂ) (w : J → ℂ) :
    star (Dᴴ *ᵥ x) ⬝ᵥ w = star x ⬝ᵥ (D *ᵥ w) := by
  rw [Matrix.star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec]

lemma Bounded.adjoint {D : Matrix I J ℂ} (hd : Bounded D B) : Bounded Dᴴ B := by
  intro x
  have h := scalar_cs x (D *ᵥ (Dᴴ *ᵥ x))
  change ‖star x ⬝ᵥ D *ᵥ (Dᴴ *ᵥ x)‖^2 ≤ _ at h
  have hp : 0 ≤ ∑ j, ‖(Dᴴ *ᵥ x) j‖^2 := by positivity
  rw [← pull,energy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at h
  rcases hp.eq_or_lt with he|he
  · rw [← he]
    positivity
  apply le_of_mul_le_mul_right _ he
  rw [← sq]
  exact (h.trans (mul_le_mul_of_nonneg_left (hd _) (by positivity))).trans_eq (by ring)

lemma Bounded.comp {D : Matrix I J ℂ} {A : Matrix J K ℂ}
    (hd : Bounded D B) (ha : Bounded A C) : Bounded (D * A) (B*C) := by
  intro x
  rw [← mulVec_mulVec,mul_pow,mul_assoc]
  exact (hd _).trans (mul_le_mul_of_nonneg_left (ha x) (sq_nonneg _))

lemma Bounded.mass_mul {D : Matrix I J ℂ} (hd : Bounded D B) (A : Matrix J K ℂ) :
    mass (D * A) ≤ B^2 * mass A := by
  rw [mass_eq,mass_eq,Finset.mul_sum]
  exact sum_le_sum fun k _ => hd (A.col k)

lemma quadratic_estimate {D : Mat I} (hd : Bounded D B) (hp : 0 ≤ B) (w : I → ℂ) :
    (star w ⬝ᵥ D *ᵥ w).re ≤ B * ∑ i, ‖w i‖^2 := by
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  exact ((scalar_cs _ _).trans (mul_le_mul_of_nonneg_left (hd w)
    (by positivity : 0 ≤ ∑ i, ‖w i‖^2))).trans_eq (by ring)

lemma Bounded.factor {D : Matrix I J ℂ} (h : Bounded (Dᴴ * D) B)
    (hp : 0 ≤ B) : Bounded D (√B) := by
  intro w
  have he := quadratic_estimate h hp w
  rw [← mulVec_mulVec,dotProduct_mulVec,← Matrix.star_mulVec,energy,Complex.ofReal_re] at he
  rwa [sq_sqrt hp]

lemma factor_of_energy {D : Matrix I J ℂ}
    (h : ∀ w, (star w ⬝ᵥ (Dᴴ * D) *ᵥ w).re ≤ ∑ i, ‖w i‖^2) :
    Bounded D 1 := by
  intro w
  have he := h w
  rw [← mulVec_mulVec,dotProduct_mulVec,← Matrix.star_mulVec,energy,Complex.ofReal_re] at he
  simpa using he

end LogRank.PPT.Cubic
