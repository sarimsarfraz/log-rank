module
public import LogRank.PPTWedge.Order

/-! The normalized alternating embedding with an arbitrary encoding of the elementary registers. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D F H I J K S : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype F] [Fintype H] [Fintype I] [Fintype J] [Fintype K] [Fintype S]

variable [DecidableEq F]

def coeff (F : Type) [Fintype F] [DecidableEq F] : ℂ :=
  ((Real.sqrt (Fintype.card (Perm F)) : ℂ))⁻¹

lemma coeff_sq : Fintype.card (Perm F) * (coeff F * coeff F) = (1 : ℂ) := by
  have hp : (0 : ℝ) < Fintype.card (Perm F) := by positivity
  rw [coeff, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.le,
    Complex.ofReal_natCast, mul_inv_cancel₀]
  positivity

lemma coeff_conj : conj (coeff F) = coeff F := by simp [coeff]

def embed (e : I ≃ (F → H)) : Matrix I (Space F H) ℂ :=
  Matrix.of fun y b => ∑ π : Perm F, if order b π = e y then phase π * coeff F else 0

variable (e : I ≃ (F → H))

omit [Fintype H] [Fintype I] in
lemma embed_order (b c : Space F H) {y : I} {π : Perm F} (hy : e y = order b π) :
    embed e y c = if c = b then phase π * coeff F else 0 := by
  simp only [embed, of_apply, hy, order_eq, ite_and]
  by_cases h : c = b <;> simp [h]

omit [Fintype H] [Fintype I] in
lemma embed_zero (b : Space F H) {y : I} (hy : ¬Function.Injective (e y)) :
    embed e y b = 0 := by
  refine sum_eq_zero fun π _ => ite_eq_right ?_
  intro he
  rw [← he] at hy
  exact hy (order_injective b π)

omit [Fintype H] [Fintype I] in
lemma embed_conj (b : Space F H) (y : I) : conj (embed e y b) = embed e y b := by
  simp [embed, apply_ite (conj : ℂ → ℂ), phase_conj, coeff_conj]

omit [Fintype H] [Fintype I] in
lemma embed_perm (b : Space F H) {x y : I} (π : Perm F) (he : e y = (e x) ∘ π) :
    embed e y b = phase π * embed e x b := by
  by_cases h : Function.Injective (e x)
  · obtain ⟨c, σ, hc⟩ := order_exists h
    have hy : e y = order c (σ * π) := by rw [he, hc]; rfl
    rw [embed_order e _ _ hy, embed_order e _ _ hc, phase_mul]
    split <;> ring
  · have hy : ¬Function.Injective (e y) := by
      rw [he]
      intro hh
      apply h
      intro i j hi
      exact π.symm.injective (hh (by simpa using hi))
    rw [embed_zero e _ h, embed_zero e _ hy, mul_zero]

omit [Fintype H] in
lemma embed_sum (b : Space F H) (f : I → ℂ) :
    ∑ y, embed e y b * f y =
      ∑ π : Perm F, phase π * coeff F * f (e.symm (order b π)) := by
  simp only [embed, of_apply, sum_mul, ← Equiv.symm_apply_eq, ite_mul, zero_mul]
  rw [sum_comm]
  simp

omit [Fintype H] in
lemma isometry [DecidableEq H] : (embed e)ᴴ * embed e = 1 := by
  ext b c
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, Complex.star_def, embed_conj]
  rw [embed_sum]
  simp only [embed_order e _ _ (e.apply_symm_apply _), Matrix.one_apply]
  by_cases h : c = b
  · subst c
    have hs (π : Perm F) : phase π * coeff F * (phase π * coeff F) = coeff F * coeff F := by
      rw [mul_mul_mul_comm, phase_sq, one_mul]
    simpa only [ite_true, hs, sum_const, card_univ, nsmul_eq_mul] using (coeff_sq (F := F))
  · simp [h, Ne.symm h]

end LogRank.PPT.Wedge
