module

public import LogRank.TransversalParity.Leading

/-!
# Isolating the top residue modulo four and modulo eight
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

lemma choose2_eq (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n:ℤ)*((n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    linear_combination ih

/-- The second interpolation polynomial at the top vanishes on the
two preceding layers. -/
def quadratic (m n : ℕ) : ℤ :=
  ((m-1).choose 2:ℤ) + (2-(m:ℤ))*n + (n.choose 2:ℤ)

lemma quadratic_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    2 * quadratic m n = ((n:ℤ)-m+1)*((n:ℤ)-m+2) := by
  unfold quadratic
  have he := choose2_eq (m-1)
  rw [Nat.cast_sub hm,Nat.cast_one] at he
  linear_combination he + choose2_eq n

lemma Pattern.first (h : Pattern a b 2) (ha : Function.Injective (Function.uncurry a))
    (hb : BitPolynomial (ground a) b (Fintype.card I)) (hv : V ∈ core a 1) :
    let A := scaled (ground a) b (Fintype.card I)
    (4 : ℤ) ∣ ((1-((Fintype.card I - V.card : ℕ):ℤ)) * up (ground a) A 0 V +
      up (ground a) A 1 V) - 2 := by
  intro A
  let m := Fintype.card I - V.card
  let f (k : ℕ) : ℤ := 1 - (m:ℤ) + (k - V.card : ℕ)
  have hf : f (Fintype.card I) = 1 := by unfold f m; omega
  have hl (k) (hk : V.card ≤ k) (hd : k < Fintype.card I) :
      2 * (2:ℤ) ∣ f k * 2^(Fintype.card I-k) := by
    by_cases he : k+1 = Fintype.card I
    · simp [show f k = 0 by unfold f m; omega]
    exact dvd_mul_of_dvd_right
      (show (2:ℤ)^2 ∣ 2^(Fintype.card I-k) from pow_dvd_pow _ (by omega)) _
  have he := h.moment ha hb (mem_filter.mp hv).1 f hf hl
  unfold A
  rw [up_eq,up_eq,mul_sum,← sum_add_distrib]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_one_right]
  simpa only [f,m,add_mul] using! he

lemma Pattern.second (h : Pattern a b 4) (ha : Function.Injective (Function.uncurry a))
    (hb : BitPolynomial (ground a) b (Fintype.card I)) (hv : V ∈ core a 2) :
    let A := scaled (ground a) b (Fintype.card I)
    let m := Fintype.card I - V.card
    (8 : ℤ) ∣ (((m-1).choose 2:ℤ) * up (ground a) A 0 V +
      (2-(m:ℤ)) * up (ground a) A 1 V + up (ground a) A 2 V) - 4 := by
  intro A m
  have hm : 1 ≤ m := by unfold m; have := (mem_filter.mp hv).2.2; omega
  let f (k : ℕ) := quadratic m (k-V.card)
  have hf : f (Fintype.card I) = 1 := by
    have he := quadratic_eq hm m
    rw [sub_self,zero_add,zero_add] at he
    change quadratic m m = 1
    omega
  have hl (k) (hk : V.card ≤ k) (hd : k < Fintype.card I) :
      2 * (4:ℤ) ∣ f k * 2^(Fintype.card I-k) := by
    by_cases h' : 3 ≤ Fintype.card I - k
    · exact dvd_mul_of_dvd_right
        (show (2:ℤ)^3 ∣ 2^(Fintype.card I-k) from pow_dvd_pow _ h') _
    have hq := quadratic_eq hm (k-V.card)
    have hz : ((k-V.card:ℕ):ℤ) - m + 1 = 0 ∨ ((k-V.card:ℕ):ℤ) - m + 2 = 0 := by
      unfold m
      omega
    rw [mul_eq_zero.mpr hz] at hq
    simp [show f k = 0 by unfold f; omega]
  have he := h.moment ha hb (mem_filter.mp hv).1 f hf hl
  unfold A
  rw [up_eq,up_eq,up_eq,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_one_right]
  simpa only [f,quadratic,add_mul,mul_assoc] using! he

#print axioms Pattern.first
#print axioms Pattern.second

end LogRank.Transversal
