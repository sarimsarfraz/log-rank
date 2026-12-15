module

public import LogRank.Inventory.Balance.Iteration

/-!
# Few failures of multiplicativity

A failure requires a split a + b = x with t(a)t(b) < t(x).
For each split the probability of containing the two portions is
at most t(x)/L². Summing over submultisets and using the total
block weight bound controls all exceptions at once.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance.System

variable {V I : Type} [DecidableEq V] {d : ℕ}
  {X : System I V d} {t : Weights V} {x a : Multiset V}

def expensive (t : Weights V) (x : Multiset V) :=
  (subs x).filter fun a => t a * t (x - a) < t x

def badMass (X : System I V d) (t : Weights V) (p : I → ℝ) :=
  ∑ i ∈ X.S ×ˢ X.S, if Splits t (X.e i.1) (X.e i.2) then 0 else p i.1 * p i.2

lemma Balanced.witness (h : X.Balanced t) {e f : Multiset V} (hb : ¬ Splits t e f) :
    ∃ x ∈ X.support, ∃ a ∈ expensive t x, a ≤ e ∧ x - a ≤ f := by
  unfold Splits at hb
  push Not at hb
  obtain ⟨a, ha, b, hb, _, _, hlt⟩ := hb
  have hx : a + b ∈ X.support := by
    by_contra hn
    rw [h.supported _ hn] at hlt
    exact hlt.not_ge (mul_nonneg (t.nn _) (t.nn _))
  exact ⟨_, hx, a, mem_filter.mpr ⟨mem_subs.mpr (Multiset.le_add_right a b), by simpa using hlt⟩,
    ha, by simpa using hb⟩

lemma Balanced.union_bound (h : X.Balanced t) :
    X.badMass t (X.aux t) ≤ ∑ x ∈ X.support, ∑ a ∈ expensive t x,
      X.marginal (X.aux t) a * X.marginal (X.aux t) (x - a) := by
  let f (i : I × I) (x a : Multiset V) :=
    if a ≤ X.e i.1 ∧ x - a ≤ X.e i.2 then X.aux t i.1 * X.aux t i.2 else 0
  have hn (i x a) : 0 ≤ f i x a := by
    unfold f
    split
    · exact mul_nonneg (X.aux_nn _ _) (X.aux_nn _ _)
    exact le_rfl
  have he (x : Multiset V) :
      (∑ a ∈ expensive t x, X.marginal (X.aux t) a * X.marginal (X.aux t) (x-a)) =
        ∑ i ∈ X.S ×ˢ X.S, ∑ a ∈ expensive t x, f i x a := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [marginal, sum_filter, sum_mul_sum, sum_product, f]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases ha : a ≤ X.e i <;> by_cases hb : x - a ≤ X.e j <;> simp [ha, hb]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  split
  · exact sum_nonneg fun x _ => sum_nonneg fun a _ => hn _ _ _
  next hb =>
    obtain ⟨x, hx, a, ha, he⟩ := h.witness hb
    calc
      _ = f i x a := (ite_eq_left he).symm
      _ ≤ ∑ b ∈ expensive t x, f i x b := single_le_sum (fun b _ => hn i x b) ha
      _ ≤ _ := single_le_sum (fun y _ => sum_nonneg fun b _ => hn i y b) hx

lemma Balanced.marginal_pair (h : X.Balanced t) (ha : a ∈ expensive t x) :
    X.marginal (X.aux t) a * X.marginal (X.aux t) (x-a) ≤ t x / scale d ^ 2 := by
  rw [le_div_iff₀' (sq_pos_of_pos (scale_pos d)), sq, mul_mul_mul_comm]
  have hn (b) := X.marginal_nn (fun i _ => X.aux_nn t i) b
  exact (mul_le_mul (h.stable _) (h.stable _) (mul_nonneg (scale_pos _).le (hn _))
    (t.nn _)).trans (mem_filter.mp ha).2.le

lemma Balanced.bad_bound (h : X.Balanced t) :
    X.badMass t (X.aux t) ≤ (2 : ℝ) ^ d * (2 ^ (26*d) / scale d ^ 2) := by
  have hl := sq_nonneg (scale d)
  refine h.union_bound.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h.mass hl) (by positivity))
  rw [sum_div, mul_sum]
  refine sum_le_sum fun x hx => (sum_le_sum fun a ha => h.marginal_pair ha).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hh : (expensive t x).card ≤ 2 ^ d := (card_filter_le _ _).trans
    ((subs_card x).trans (Nat.pow_le_pow_right (by decide) (X.size hx)))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (div_nonneg (t.nn _) hl)

lemma Balanced.bad_small (h : X.Balanced t) (hd : 1 ≤ d) :
    4 * (2 : ℝ) ^ (2*d) * X.badMass t (X.aux t) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left h.bad_bound (by positivity)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos (scale_pos d)), one_mul]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add,
    scale, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma Balanced.bad_q (h : X.Balanced t) (hd : 1 ≤ d) :
    4 * (2 : ℝ) ^ (2*d) * X.badMass t (X.q t) ≤ X.Z t ^ 2 := by
  have he : X.badMass t (X.aux t) = X.badMass t (X.q t) / X.Z t ^ 2 := by
    rw [badMass, badMass, sum_div]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact (zero_div _).symm
    rw [aux, aux, div_mul_div_comm, sq]
  have hb := h.bad_small hd
  rw [he, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos h.covers.Z_pos), one_mul] at hb
  exact hb

lemma Balanced.aux_le_M (h : X.Balanced t) {i : I} (hi : i ∈ X.S) :
    X.aux t i ≤ t.M (X.e i) := by
  by_cases he : X.e i = 0
  · rw [he, Weights.M_zero]
    exact h.covers.aux_le hi
  have hs := X.marginal_self (fun j _ => X.aux_nn t j) hi
  exact hs.trans ((le_mul_of_one_le_left ((X.aux_nn _ _).trans hs) (scale_ge d)).trans
    ((h.stable _).trans (t.self_le he)))

lemma Balanced.ratio (h : X.Balanced t) {i : I} (hi : i ∈ X.S) :
    X.p i / t.M (X.e i) ≤ Real.sqrt (X.Z t) := by
  by_cases hp : X.p i = 0
  · rw [hp, zero_div]
    exact Real.sqrt_nonneg _
  have hv := h.covers.M_pos hi hp
  have he : (X.p i / t.M (X.e i)) ^ 2 ≤ X.Z t := by
    rw [div_pow, sq (t.M _), div_mul_eq_div_div, div_le_iff₀ hv, mul_comm]
    exact (div_le_iff₀ h.covers.Z_pos).mp (h.aux_le_M hi)
  exact (Real.le_sqrt_of_sq_le he)

end LogRank.Balance.System
