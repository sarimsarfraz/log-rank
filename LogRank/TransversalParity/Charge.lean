module

public import LogRank.TransversalParity.Residues

/-!
# Counting forced energy strictly below the top degree
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Energy Triple Adjacent

variable [Fintype I] {a : I → Fin 3 → X} {b : Finset X → ℤ}
  {p : ℤ} {V : Finset X}

namespace Adjacent
variable {A : Finset X → ℤ}

lemma abs_cost (he : ∀ U, 2 ∣ A U) (S V : Finset X) (j : ℕ) :
    2 * |up S A j V| ≤ up S (fun U => (A U)^2) j V := by
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs A (layer S j V)) (by norm_num : (0:ℤ) ≤ 2)).trans
  unfold up
  rw [mul_sum]
  refine sum_le_sum fun U _ => ?_
  have hp := he U
  rcases (show A U ≤ -2 ∨ A U = 0 ∨ 2 ≤ A U by omega) with h|h|h
  · rw [abs_of_nonpos (by omega : A U ≤ 0)]
    nlinarith
  · simp [h]
  rw [abs_of_nonneg (by omega : 0 ≤ A U)]
  nlinarith

lemma zero_or_four (he : ∀ U, 2 ∣ A U) (S V : Finset X) (j : ℕ) :
    up S A j V = 0 ∨ 4 ≤ up S (fun U => (A U)^2) j V := by
  have he' : 2 ∣ up S A j V := dvd_sum (fun U _ => he U)
  have h := abs_cost he S V j
  have hh := le_abs_self (up S A j V)
  have hh' := neg_le_abs (up S A j V)
  omega

lemma nn (S V : Finset X) (A : Finset X → ℤ) (j : ℕ) :
    0 ≤ up S (fun U => (A U)^2) j V := sum_nonneg fun _ _ => sq_nonneg _

lemma first_charge {S : Finset X} {r : ℤ} (he : ∀ U, 2 ∣ A U)
    (h : 4 ∣ (r * up S A 0 V + up S A 1 V) - 2) :
    4 ≤ up S (fun U => (A U)^2) 0 V + up S (fun U => (A U)^2) 1 V := by
  have h₀ := nn S V A 0
  have h₁ := nn S V A 1
  rcases zero_or_four he S V 0 with hz|hz
  · rw [hz,mul_zero,zero_add] at h
    rcases zero_or_four he S V 1 with hs|hs <;> omega
  omega

lemma second_charge {S : Finset X} {r t : ℤ} (he : ∀ U, 2 ∣ A U)
    (h : 8 ∣ (r * up S A 0 V + t * up S A 1 V + up S A 2 V) - 4) :
    8 ≤ 2 * up S (fun U => (A U)^2) 0 V + 2 * up S (fun U => (A U)^2) 1 V +
      up S (fun U => (A U)^2) 2 V := by
  have h₀ := nn S V A 0
  have h₁ := nn S V A 1
  have h₂ := nn S V A 2
  rcases zero_or_four he S V 0 with hz|hz
  swap
  · omega
  rcases zero_or_four he S V 1 with hs|hs
  swap
  · omega
  rw [hz,hs,mul_zero,mul_zero,zero_add,zero_add] at h
  have hu := abs_cost he S V 2
  have hh := le_abs_self (up S A 2 V)
  have hh' := neg_le_abs (up S A 2 V)
  omega

lemma degree_charge (S : Finset X) (A : Finset X → ℤ)
    {d l : ℕ} {H : Finset (Finset X)} (h : ∀ V ∈ H, V.Nonempty ∧ V.card+l < d)
    {j : ℕ} (hj : j ≤ l) :
    (∑ V ∈ H, up S (fun U => (A U)^2) j V) ≤
      ((d-1).choose j:ℤ) * mass S d A := by
  exact up_mass S A fun V hv => ⟨(h _ hv).1,by have := (h _ hv).2; omega⟩

end Adjacent

variable [Nonempty I]

theorem Pattern.first_bound (h : Pattern a b 2)
    (ha : Function.Injective (Function.uncurry a))
    (hb : BitPolynomial (ground a) b (Fintype.card I)) :
    4 * ((core a 1).card:ℤ) ≤ (Fintype.card I:ℤ) *
      ((4:ℤ)^(Fintype.card I-1) - 3^(Fintype.card I) * 2^2) := by
  let d := Fintype.card I
  let S := ground a
  let A := scaled S b d
  let Z (U) := A U^2
  have he : ∀ U, 2 ∣ A U := h.even (by decide) hb
  have hh (V) (hv : V ∈ core a 1) : V.Nonempty ∧ V.card + 1 < d := (mem_filter.mp hv).2
  have h₀ := degree_charge S A hh (Nat.zero_le _)
  have h₁ := degree_charge S A hh (by decide : 1 ≤ 1)
  have hd : 1 ≤ d := Fintype.card_pos
  have hi : mass S d A ≤ (4:ℤ)^(d-1)-3^d*2^2 :=
    le_sub_iff_add_le.mpr (split_budget ha hb (h.big ha))
  calc
    _ = ∑ _V ∈ core a 1, (4:ℤ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ V ∈ core a 1, (up S Z 0 V + up S Z 1 V) :=
      sum_le_sum fun _ hv => first_charge he (h.first ha hb hv)
    _ ≤ (d:ℤ) * mass S d A := by
      rw [sum_add_distrib]
      apply (add_le_add h₀ h₁).trans
      rw [Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_sub hd,Nat.cast_one]
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

#print axioms Pattern.first_bound

theorem Pattern.second_bound (h : Pattern a b 4)
    (ha : Function.Injective (Function.uncurry a))
    (hb : BitPolynomial (ground a) b (Fintype.card I)) :
    8 * ((core a 2).card:ℤ) ≤ (2 * (Fintype.card I:ℤ) + (Fintype.card I-1).choose 2) *
      ((4:ℤ)^(Fintype.card I-1) - 3^(Fintype.card I) * 4^2) := by
  let d := Fintype.card I
  let S := ground a
  let A := scaled S b d
  let Z (U) := A U^2
  have he : ∀ U, 2 ∣ A U := h.even (by decide) hb
  have hh (V) (hv : V ∈ core a 2) : V.Nonempty ∧ V.card + 2 < d := (mem_filter.mp hv).2
  have h₀ := degree_charge S A hh (Nat.zero_le _)
  have h₁ := degree_charge S A hh (by decide : 1 ≤ 2)
  have h₂ := degree_charge S A hh le_rfl
  have hd : 1 ≤ d := Fintype.card_pos
  have hi : mass S d A ≤ (4:ℤ)^(d-1)-3^d*4^2 :=
    le_sub_iff_add_le.mpr (split_budget ha hb (h.big ha))
  calc
    _ = ∑ _V ∈ core a 2, (8:ℤ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ V ∈ core a 2, (2 * up S Z 0 V + 2 * up S Z 1 V + up S Z 2 V) :=
      sum_le_sum fun _ hv => second_charge he (h.second ha hb hv)
    _ ≤ (2 * (d:ℤ) + (d-1).choose 2) * mass S d A := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_add]
      apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
        (by norm_num : (0:ℤ) ≤ 2)) h₂).trans
      rw [Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_sub hd,Nat.cast_one]
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

#print axioms Pattern.second_bound


end LogRank.Transversal
