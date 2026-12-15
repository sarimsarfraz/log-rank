module
public import LogRank.PPTWedge.Spec

/-! Normalization, and a vector criterion for perfect score on a two-site reduction. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {A S B : Type} [Fintype A] [Fintype B] [Fintype S] [DecidableEq S]

lemma scale_unit (u : A → ℂ) {x : A} (hx : u x ≠ 0) :
    ∃ c : ℂ, ∑ a, ‖c * u a‖ ^ 2 = 1 := by
  let r := ∑ a, ‖u a‖ ^ 2
  have hr : 0 < r := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, mem_univ _, pow_pos (norm_pos_iff.mpr hx) 2⟩
  refine ⟨((Real.sqrt r : ℂ))⁻¹, ?_⟩
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hr.le]
  exact inv_mul_cancel₀ hr.ne'

lemma perfect_of_fixed {w : (S → B) → ℂ} {M : Mat (B × B)} (hw : ∑ x, ‖w x‖ ^ 2 = 1)
    (he : ∀ i j : S, ∀ h : i ≠ j, ∀ r : Rest h → B,
      M *ᵥ (fun p => w (pair B h (p,r))) = (fun p => w (pair B h (p,r)))) : Perfect M w hw := by
  intro i j h
  let G := (ket w hw).retain (pair B h)
  have hmg : M * G.A = G.A := by
    ext x y
    simp only [G, Matrix.mul_apply, State.retain_apply, ket, vecMulVec_apply, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact congrArg (fun z => z * star w (pair B h (y,r))) (congrFun (he i j h r) x)
  rw [hmg, G.tr, Complex.one_re]

end LogRank.PPT.Wedge
