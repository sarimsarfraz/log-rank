module
public import LogRank.DyadicCND.Spec
public import LogRank.Queries
public import LogRank.Fourier

/-!
# Negative type and binary cuts

An elementary real Walsh expansion identifies the negative type cone
with the nonnegative combinations of binary cuts when the price of zero vanishes.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G]

namespace Cross

def bit (q : AddChar G ℂ) (a : G) := (q a).re

@[simp] lemma bit_zero (q : AddChar G ℂ) : bit q 0 = 1 := by simp [bit]

@[simp] lemma zero_bit (a : G) : bit (0 : AddChar G ℂ) a = 1 := by simp [bit]

lemma bit_sign (hg : ∀ a : G, a+a = 0) (q : AddChar G ℂ) (a : G) :
    bit q a = 1 ∨ bit q a = -1 := by
  rcases binary_char hg q a with h|h <;> simp [bit, h]

lemma bit_add (hg : ∀ a : G, a+a = 0) (q : AddChar G ℂ) (a b : G) :
    bit q (a+b) = bit q a * bit q b := by
  rcases binary_char hg q a with h|h <;> simp [bit, AddChar.map_add_eq_mul, h]

variable [Fintype G]

lemma sum_bit (a : G) : (∑ q : AddChar G ℂ, bit q a) =
    if a = 0 then (Fintype.card G : ℝ) else 0 := by
  simpa [bit, apply_ite] using congrArg Complex.re (AddChar.sum_apply_eq_ite a)

lemma bit_sum {q : AddChar G ℂ} (hq : q ≠ 0) : ∑ a, bit q a = 0 := by
  simpa [bit, hq] using congrArg Complex.re q.sum_eq_ite

def coeff (d : G → ℝ) (q : AddChar G ℂ) := (∑ a, d a * bit q a) / (Fintype.card G : ℝ)

lemma inversion (hg : ∀ a : G, a+a = 0) (d : G → ℝ) (x : G) :
    (∑ q : AddChar G ℂ, coeff d q * bit q x) = d x := by
  have he (a : G) : a+x = 0 ↔ a = x := by
    exact ⟨fun h => add_right_cancel (h.trans (hg x).symm), fun h => h ▸ hg _⟩
  simp_rw [coeff, div_mul_eq_mul_div, sum_mul, mul_assoc, ← bit_add hg]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, sum_bit, he]
  simp [mul_ite, Fintype.card_ne_zero]

lemma sign_coeff (hg : ∀ a : G, a+a = 0) {d : G → ℝ} (hd : NegativeType d)
    {q : AddChar G ℂ} (hq : q ≠ 0) : coeff d q ≤ 0 := by
  have hn := hd (bit q) (bit_sum hq)
  have he (a : G) :
      (∑ b, d (a+b) * bit q a * bit q b) = ∑ b, d b * bit q b := by
    rw [← sum_shift a (fun b => d b * bit q b)]
    simp only [bit_add hg, mul_assoc]
  simp_rw [he] at hn
  rw [sum_const, card_univ, nsmul_eq_mul] at hn
  exact div_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right hn (by positivity))
    (Nat.cast_nonneg _)

end Cross

variable [Fintype G]

theorem NegativeType.cuts {d : G → ℝ} (hd : NegativeType d) (hg : ∀ a : G, a+a = 0)
    (h₀ : d 0 = 0) : CutPrice d := by
  let c (q : AddChar G ℂ) := if q = 0 then 0 else -Cross.coeff d q
  refine ⟨AddChar G ℂ, inferInstance, c, Cross.bit, ?_, Cross.bit_sign hg, Cross.bit_add hg, ?_⟩
  · intro q
    dsimp [c]
    split
    · exact le_rfl
    · exact neg_nonneg.mpr (Cross.sign_coeff hg hd ‹_›)
  intro a
  have he (q : AddChar G ℂ) :
      c q * (1-Cross.bit q a) = Cross.coeff d q * Cross.bit q a - Cross.coeff d q * Cross.bit q 0 := by
    by_cases h : q = 0
    · simp [h]
    · simp only [c, ite_eq_right h, Cross.bit_zero]
      ring
  simp_rw [he]
  rw [sum_sub_distrib, Cross.inversion hg, Cross.inversion hg, h₀, sub_zero]

theorem CutPrice.negative {d : G → ℝ} (hd : CutPrice d) : NegativeType d := by
  obtain ⟨I, _, c, χ, hc, _, hχ, he⟩ := hd
  intro v hv
  simp_rw [he, hχ, sum_mul]
  calc
    _ = ∑ i, ∑ a, ∑ b, c i * (1 - χ i a * χ i b) * v a * v b := by
      rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset G))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      have hi (a b : G) :
          c i * (1 - χ i a * χ i b) * v a * v b =
            c i * v a * v b - c i * (χ i a * v a) * (χ i b * v b) := by ring
      simp_rw [hi, sum_sub_distrib, ← mul_sum, hv, mul_zero, sum_const_zero, ← sum_mul]
      rw [← mul_sum]
      nlinarith only [mul_nonneg (hc i) (sq_nonneg (∑ a, χ i a * v a))]

end LogRank.Dyadic
