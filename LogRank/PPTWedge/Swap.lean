module
public import LogRank.PPTWedge.Spec
public import Mathlib.Tactic.Module

/-! Exchange of a shared register and the compression of the even projector. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D F H I J K S : Type}


abbrev Joint (D I J : Type) := (D × I) × (D × J)

def cross (x : Joint D I J) : Joint D I J := ((x.2.1, x.1.2), (x.1.1, x.2.2))

lemma cross_cross (x : Joint D I J) : cross (cross x) = x := rfl

variable [DecidableEq D] [DecidableEq I] [DecidableEq J]

def exchange (D I J : Type) [DecidableEq D] [DecidableEq I] [DecidableEq J] : Mat (Joint D I J) :=
  Matrix.of fun x y => if cross x = y then 1 else 0

lemma exchange_adj : (exchange D I J)ᴴ = exchange D I J := by
  ext x y
  have he : cross y = x ↔ cross x = y := by
    constructor <;> intro h <;> simp only [← h, cross_cross]
  simp [exchange, apply_ite (star : ℂ → ℂ), he]

variable [Fintype D] [Fintype I] [Fintype J]

lemma exchange_mul (X : Matrix (Joint D I J) K ℂ) (x : Joint D I J) (k : K) :
    (exchange D I J * X) x k = X (cross x) k := by
  simp [Matrix.mul_apply, exchange, ite_mul]

lemma exchange_vec (v : Joint D I J → ℂ) (x : Joint D I J) :
    (exchange D I J *ᵥ v) x = v (cross x) := by
  simp [mulVec, dotProduct, exchange, ite_mul]

lemma exchange_sq : exchange D I J * exchange D I J = 1 := by
  ext x y
  rw [exchange_mul, exchange, of_apply, cross_cross, Matrix.one_apply]

def evenPart (D I J : Type) [DecidableEq D] [DecidableEq I] [DecidableEq J] : Mat (Joint D I J) :=
  (1 / 2 : ℝ) • (1 + exchange D I J)

omit [Fintype D] [Fintype I] [Fintype J] in
lemma evenPart_adj : (evenPart D I J)ᴴ = evenPart D I J := by
  simp [evenPart, exchange_adj]

lemma evenPart_sq : evenPart D I J * evenPart D I J = evenPart D I J := by
  rw [evenPart, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, exchange_sq]
  module

lemma positive : (evenPart D I J).PosSemidef := by
  simpa only [evenPart_adj, evenPart_sq] using posSemidef_conjTranspose_mul_self (evenPart D I J)

lemma complementary : (1 - evenPart D I J).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - evenPart D I J)
  rw [conjTranspose_sub, conjTranspose_one, evenPart_adj, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, evenPart_sq, sub_self, sub_zero] at h
  exact h

lemma fixed {v : Joint D I J → ℂ} (h : ∀ x, v (cross x) = v x) : evenPart D I J *ᵥ v = v := by
  have he : exchange D I J *ᵥ v = v := funext fun x => (exchange_vec v x).trans (h x)
  rw [evenPart, smul_mulVec, add_mulVec, one_mulVec, he]
  module

variable (L : Matrix (D × I) A ℂ) (R : Matrix (D × J) B ℂ)

def effect : Mat (A × B) := (L ⊗ₖ R)ᴴ * evenPart D I J * (L ⊗ₖ R)

lemma effect_psd : (effect L R).PosSemidef := positive.conjTranspose_mul_mul_same _

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq D] [DecidableEq I] [DecidableEq J] in
lemma joint_isometry (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) :
    (L ⊗ₖ R)ᴴ * (L ⊗ₖ R) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hl, hr, one_kronecker_one]

lemma effect_complement (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) :
    (1 - effect L R).PosSemidef := by
  have h := complementary.conjTranspose_mul_mul_same (L ⊗ₖ R)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, joint_isometry L R hl hr] at h
  exact h

lemma effect_fixed [Fintype A] [Fintype B] (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1)
    (v : A × B → ℂ) (hv : ∀ x, ((L ⊗ₖ R) *ᵥ v) (cross x) = ((L ⊗ₖ R) *ᵥ v) x) :
    effect L R *ᵥ v = v := by
  rw [effect, ← mulVec_mulVec, ← mulVec_mulVec, fixed hv,
    mulVec_mulVec, joint_isometry L R hl hr, one_mulVec]

end LogRank.PPT.Wedge
