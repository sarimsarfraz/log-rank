module

public import LogRank.Fourier
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Linarith

/-!
# Orders of frequencies of sign functions

Writing the Fourier numerator as a rational polynomial evaluated at a
primitive root of unity shows that every generator of a supported cyclic
group is supported. This uses the equality of minimal polynomials and
avoids extending any field automorphism to the entire complex field.
-/

@[expose] public section
noncomputable section

namespace LogRank
open Finset Polynomial
open scoped Classical ComplexConjugate

/-- The stronger odd bound lets the factor two appear at most once in a
coprime product. -/
theorem totient_sq_bounds (m : ℕ) :
    m ≤ 2 * m.totient ^ 2 ∧ (¬ 2 ∣ m → m ≤ m.totient ^ 2) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p n hp hn =>
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.totient_prime_pow_succ hp]
    have hs : p^e ≤ (p^e)^2 := Nat.le_self_pow (by decide) _
    by_cases h : p = 2
    · subst p
      rw [pow_succ']
      simp only [Nat.reduceSub, mul_one]
      exact ⟨Nat.mul_le_mul_left 2 hs, fun h ↦ (h (Nat.dvd_mul_right _ _)).elim⟩
    · have h3 : 3 ≤ p := by have := hp.two_le; omega
      have hsq : p ≤ (p-1)^2 := by
        have ht : p = (p-1) + 1 := by omega
        nlinarith [show 2 ≤ p - 1 by omega]
      have hle : p ^ (e+1) ≤ (p ^ e * (p - 1)) ^ 2 := by
        rw [pow_succ, mul_pow]
        exact Nat.mul_le_mul hs hsq
      exact ⟨hle.trans (Nat.le_mul_of_pos_left _ (by decide)), fun _ ↦ hle⟩
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · by_cases h : 2 ∣ a
      · have h' : ¬ 2 ∣ b := by
          intro hd
          have h2 := Nat.dvd_gcd h hd
          rw [hab.gcd_eq_one] at h2
          exact absurd h2 (by decide)
        rw [← mul_assoc]
        exact Nat.mul_le_mul ha.1 (hb.2 h')
      · rw [mul_left_comm]
        exact Nat.mul_le_mul (ha.2 h) hb.1
    · intro h
      exact Nat.mul_le_mul (ha.2 (fun h' ↦ h (dvd_mul_of_dvd_left h' b)))
        (hb.2 (fun h' ↦ h (dvd_mul_of_dvd_right h' a)))

variable {G : Type} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- Represent all conjugate character values as powers of the same root. -/
theorem char_conj_exponents (s : AddChar G ℂ) {m : ℕ} [NeZero m]
    (hm : m • s = 0) {ζ : ℂ} (hz : IsPrimitiveRoot ζ m) :
    ∃ e : G → ℕ, ∀ x, ζ ^ e x = conj (s x) := by
  have hx (x : G) : conj (s x)^m = 1 := by
    rw [← map_pow, ← AddChar.nsmul_apply, hm, AddChar.zero_apply, map_one]
  choose e _ he using fun x ↦ hz.eq_pow_of_pow_eq_one (hx x)
  exact ⟨e, he⟩

/-- A rational polynomial whose evaluations yield the Fourier numerators
for all multiples of a fixed frequency. -/
def numeratorPolynomial (f : G → Bool) (e : G → ℕ) : ℚ[X] :=
  ∑ x, if f x then X ^ e x else -(X ^ e x)

theorem eval_numerator (f : G → Bool) (s : AddChar G ℂ)
    {ζ : ℂ} {e : G → ℕ} (he : ∀ x, ζ ^ e x = conj (s x)) (u : ℕ) :
    coeff f (u • s) =
      aeval (ζ ^ u) (numeratorPolynomial f e) / (Fintype.card G : ℂ) := by
  rw [coeff, numeratorPolynomial, map_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [AddChar.nsmul_apply, map_pow, ← he x, pow_right_comm]
  cases h : f x <;> simp [sign]

/-- Vanishing at one primitive root implies vanishing at every primitive
root of that order. -/
theorem primitive_vanishing {m : ℕ} [NeZero m] {ζ η : ℂ}
    (hz : IsPrimitiveRoot ζ m) (hh : IsPrimitiveRoot η m) {P : ℚ[X]} :
    aeval η P = 0 → aeval ζ P = 0 := by
  have hi := cyclotomic.irreducible_rat (NeZero.pos m)
  rw [← minpoly.dvd_iff, ← minpoly.dvd_iff,
    ← hz.minpoly_eq_cyclotomic_of_irreducible hi,
    ← hh.minpoly_eq_cyclotomic_of_irreducible hi]
  exact id

theorem support_nsmul_coprime (f : G → Bool) (s : AddChar G ℂ) (hs : s ∈ support f)
    (u : ℕ) (hu : u.Coprime (addOrderOf s)) : u • s ∈ support f := by
  let m := addOrderOf s
  let : NeZero m := NeZero.of_pos (addOrderOf_pos s)
  have hz := Complex.isPrimitiveRoot_exp m (NeZero.ne _)
  obtain ⟨e, he⟩ := char_conj_exponents s (addOrderOf_nsmul_eq_zero s) hz
  have he1 := eval_numerator f s he 1
  rw [one_smul, pow_one] at he1
  rw [mem_support] at hs ⊢
  intro h
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eval_numerator f s he u, div_eq_zero_iff] at h
  have hzero := primitive_vanishing hz (hz.pow_of_coprime u hu) (h.resolve_right hn)
  apply hs
  rw [he1, hzero, zero_div]

theorem support_totient (f : G → Bool) (s : AddChar G ℂ) (hs : s ∈ support f) :
    (addOrderOf s).totient ≤ sparsity f := by
  let m := addOrderOf s
  let : NeZero m := NeZero.of_pos (addOrderOf_pos s)
  let gen : (ZMod m)ˣ → support f := fun u ↦
    ⟨(u : ZMod m).val • s, support_nsmul_coprime f s hs _ (ZMod.val_coe_unit_coprime u)⟩
  have hi : Function.Injective gen := by
    intro u v h
    have he : (u : ZMod m).val • s = (v : ZMod m).val • s := congrArg Subtype.val h
    have hh := (ZMod.natCast_eq_natCast_iff _ _ m).mpr (nsmul_eq_nsmul_iff_modEq.mp he)
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hh
    exact Units.ext hh
  have hc := Fintype.card_le_of_injective gen hi
  rw [ZMod.card_units_eq_totient, Fintype.card_coe] at hc
  exact hc

/-- A supported character has order at most twice the squared sparsity. -/
theorem support_order (f : G → Bool) (s : AddChar G ℂ) (hs : s ∈ support f) :
    addOrderOf s ≤ 2 * sparsity f ^ 2 :=
  (totient_sq_bounds _).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (support_totient f s hs) 2))

end LogRank
