module
public import LogRank.PPTWedge.Swap
public import LogRank.PPTWedge.Operator

/-! Partial transpose of a compressed exchange with a trivial trailing register on the right. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {A B D I : Type}

def kernel [Fintype D] (L : Matrix (D × I) A ℂ) (R : Matrix (D × Unit) B ℂ) :
    Matrix (A × B) I ℂ := Matrix.of fun x t => ∑ p, conj (L (p,t) x.1) * R (p,()) x.2

lemma pt_identity [DecidableEq A] [DecidableEq B] : pt (1 : Mat (A × B)) = 1 := by
  ext x y
  simp [pt, Matrix.one_apply, Prod.ext_iff, eq_comm]

lemma pt_diff (M N : Mat (A × B)) : pt (M - N) = pt M - pt N := rfl

variable [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
  (L : Matrix (D × I) A ℂ) (R : Matrix (D × Unit) B ℂ)

lemma pt_exchange :
    pt ((L ⊗ₖ R)ᴴ * exchange D I Unit * (L ⊗ₖ R)) = kernel L R * (kernel L R)ᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.mul_assoc, pt, of_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, exchange_mul, conjTranspose_apply,
    Complex.star_def, cross, kronecker_apply, kernel, of_apply, map_sum, map_mul,
    starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

variable [DecidableEq A] [DecidableEq B]

lemma pt_effect (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) :
    pt (effect L R) = (1 / 2 : ℝ) • (1 + kernel L R * (kernel L R)ᴴ) := by
  rw [← pt_exchange, ← pt_identity, effect, evenPart, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, joint_isometry _ _ hl hr]
  rfl

lemma rejection_kernel (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1)
    (h : (pt (1 - effect L R)).PosSemidef) :
    (1 - kernel L R * (kernel L R)ᴴ).PosSemidef := by
  rw [pt_diff, pt_identity, pt_effect L R hl hr] at h
  convert h.smul (by norm_num : (0 : ℝ) ≤ 2) using 1
  module

end LogRank.PPT.Wedge
