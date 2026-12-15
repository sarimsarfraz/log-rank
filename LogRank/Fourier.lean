module
public import Challenge

/-! Finite Fourier inversion, products, and Parseval with the normalization of the challenge. -/

@[expose] public section
noncomputable section

namespace LogRank
open Finset
open scoped Classical ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G]

@[simp] lemma mem_support {f : G → Bool} {s : AddChar G ℂ} :
    s ∈ support f ↔ coeff f s ≠ 0 := by simp [support]

@[simp] lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> simp [sign]
@[simp] lemma abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
@[simp] lemma norm_sign (b : Bool) : ‖(sign b : ℂ)‖ = 1 := by simp
lemma sign_injective : Function.Injective sign := by
  intro x y
  cases x <;> cases y <;> norm_num [sign]

lemma char_orthogonal (s t : AddChar G ℂ) :
    ∑ x, s x * conj (t x) = if s = t then (Fintype.card G : ℂ) else 0 := by
  simpa only [AddChar.sub_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
    sub_eq_zero] using (s - t).sum_eq_ite

lemma fourier_inversion_full (f : G → Bool) (x : G) :
    (sign (f x) : ℂ) = ∑ s : AddChar G ℂ, coeff f s * s x := by
  have he (s : AddChar G ℂ) (y : G) :
      (sign (f y) : ℂ) * conj (s y) * s x = sign (f y) * s (x - y) := by
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
    ring
  simp_rw [coeff, div_mul_eq_mul_div, sum_mul, he]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp [mul_ite, Fintype.card_ne_zero]

theorem fourier_inversion (f : G → Bool) (x : G) :
    (sign (f x) : ℂ) = ∑ s ∈ support f, coeff f s * s x := by
  rw [fourier_inversion_full, support, sum_filter_of_ne]
  exact fun s _ h => left_ne_zero_of_mul h

lemma sparsity_pos (f : G → Bool) : 0 < sparsity f := by
  by_contra! h
  have he : support f = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hx := fourier_inversion f 0
  rw [he, sum_empty] at hx
  simpa using congrArg norm hx

/-- Uniqueness of the coefficients in any finite character expansion. -/
lemma coeff_of_expansion (f : G → Bool) (c : AddChar G ℂ → ℂ)
    (hc : ∀ x, (sign (f x) : ℂ) = ∑ s, c s * s x)
    (t : AddChar G ℂ) : coeff f t = c t := by
  simp_rw [coeff, hc, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, char_orthogonal]
  simp [mul_ite, Fintype.card_ne_zero]

lemma parseval (f : G → Bool) :
    ∑ s : AddChar G ℂ, ‖coeff f s‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.conj_mul']
  have hh (s : AddChar G ℂ) :
      conj (coeff f s) = (∑ x, (sign (f x) : ℂ) * s x) / Fintype.card G := by
    simp [coeff]
  simp_rw [hh, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  have hh' (x : G) : (∑ s : AddChar G ℂ, (sign (f x) : ℂ) * s x * coeff f s) = 1 := by
    simp_rw [mul_assoc, mul_comm _ (coeff f _)]
    rw [← mul_sum, ← fourier_inversion_full, ← sq]
    exact_mod_cast sign_sq (f x)
  simp [hh', Fintype.card_ne_zero]

end LogRank
