module

public import LogRank.MixedSampling.Spec
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting all adaptive switch-query paths by summing out a fresh index
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

open Function
variable {I J B : Type} [DecidableEq I] [DecidableEq J]

/-- Count possible queried paths of a prescribed length. The existence
of other choices of the next switch can only increase this count. -/
def score (A : J → Finset I) : ℕ → Finset J → Finset I → ℕ
  | 0, _, _ => 1
  | n+1, K, U =>
    if h : U.Nonempty then
      ∑ j ∈ K, if h.choose ∈ A j then
        (score A n (K.erase j) U + score A n (K.erase j) (U \ A j)) else 0
    else 0

lemma score_congr {A C : J → Finset I} (n : ℕ) (K : Finset J) (U : Finset I)
    (h : ∀ j ∈ K, A j = C j) : score A n K U = score C n K U := by
  induction n generalizing K U with
  | zero => rfl
  | succ n ih =>
    rw [score,score]
    split_ifs
    · refine sum_congr rfl fun j hj => ?_
      have hh : ∀ i ∈ K.erase j, A i = C i := fun i hi => h i (mem_of_mem_erase hi)
      rw [h j hj,ih _ U hh,ih _ (U \ C j) hh]
    rfl

lemma score_update (A : B → Finset I) (x : J → B) (j : J) (b : B)
    (n : ℕ) (K : Finset J) (U : Finset I) :
    score (A ∘ update x j b) n (K.erase j) U = score (A ∘ x) n (K.erase j) U := by
  apply score_congr
  intro i hi
  simp [update_of_ne (mem_erase.mp hi).1]

def swapEntry (B : Type) (j : J) : B × (J → B) ≃ B × (J → B) where
  toFun p := (p.2 j,update p.2 j p.1)
  invFun p := (p.2 j,update p.2 j p.1)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype B] [Fintype J]

lemma average (j : J) (f : (J → B) → ℕ) :
    Fintype.card B * ∑ x, f x = ∑ b, ∑ x, f (update x j b) := by
  have h := (swapEntry B j).sum_comp (fun p => f p.2)
  simp only [Fintype.sum_prod_type,swapEntry,Equiv.coe_fn_mk,sum_const,card_univ,
    smul_eq_mul] at h
  exact h.symm

variable {n q : ℕ}

def branch (A : B → Finset I) (j : J) (n : ℕ) (K : Finset J) (U : Finset I)
    (i : I) (x : J → B) :=
  if i ∈ A (x j) then score (A ∘ x) n (K.erase j) U +
    score (A ∘ x) n (K.erase j) (U \ A (x j)) else 0

lemma branch_sum (A : B → Finset I)
    (ha : ∀ i, (univ.filter fun b => i ∈ A b).card ≤ q)
    (ih : ∀ K U, (∑ x : J → B, score (A ∘ x) n K U) * 2^n ≤ Fintype.card (J → B))
    (j : J) (K : Finset J) (U : Finset I) (i : I) :
    Fintype.card B * (∑ x, branch A j n K U i x) * 2^(n+1) ≤
      q * (4 * Fintype.card (J → B)) := by
  rw [average j,sum_mul]
  calc
    _ ≤ ∑ b, if i ∈ A b then 4 * Fintype.card (J → B) else 0 := by
      refine sum_le_sum fun b _ => ?_
      by_cases hb : i ∈ A b
      · simp only [branch,update_self,hb,ite_true,score_update,sum_add_distrib]
        rw [pow_succ,← mul_assoc,add_mul]
        have hl := ih (K.erase j) U
        have hr := ih (K.erase j) (U \ A b)
        omega
      · simp [branch,hb]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (ha i)

variable [Nonempty B]

/-- The score has average at most 2⁻ⁿ if at most a fraction 1/(4m)
of available blocks contains any given coordinate, with m switches. -/
theorem score_bound (A : B → Finset I)
    (ha : ∀ i, (univ.filter fun b => i ∈ A b).card ≤ q)
    (hq : 4 * Fintype.card J * q ≤ Fintype.card B) (n : ℕ) (K : Finset J) (U : Finset I) :
    (∑ x : J → B, score (A ∘ x) n K U) * 2^n ≤ Fintype.card (J → B) := by
  induction n generalizing K U with
  | zero => simp [score]
  | succ n ih =>
    by_cases hU : U.Nonempty
    · have he (x : J → B) :
          score (A ∘ x) (n+1) K U = ∑ j ∈ K, branch A j n K U hU.choose x := by
        rw [score,dite_eq_left hU]
        rfl
      simp_rw [he]
      rw [sum_comm]
      apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := B))
      rw [← mul_assoc,mul_sum,sum_mul]
      calc
        _ ≤ ∑ _ ∈ K, q * (4 * Fintype.card (J → B)) :=
          sum_le_sum fun j _ => branch_sum A ha ih j K U _
        _ = (4 * K.card * q) * Fintype.card (J → B) := by
          rw [sum_const,smul_eq_mul]
          ring
        _ ≤ _ := Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_univ K))).trans hq)
    simp [score,hU]

theorem choose_switches (A : B → Finset I)
    (ha : ∀ i, (univ.filter fun b => i ∈ A b).card ≤ q)
    (hq : 4 * Fintype.card J * q ≤ Fintype.card B)
    (S : Finset (Finset I)) (Z : Finset I) (hs : S.card < 2^n) :
    ∃ x : J → B, ∀ U ∈ S, score (A ∘ x) n univ (U \ Z) = 0 := by
  by_contra! he
  have hp (x : J → B) : 1 ≤ ∑ U ∈ S, score (A ∘ x) n univ (U \ Z) := by
    obtain ⟨U,hU,hx⟩ := he x
    exact (Nat.one_le_iff_ne_zero.mpr hx).trans
      (single_le_sum (f := fun U => score (A ∘ x) n univ (U \ Z))
        (fun _ _ => Nat.zero_le _) hU)
  have hh := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [sum_const,card_univ,smul_eq_mul,mul_one,sum_comm] at hh
  have hlt : Fintype.card (J → B) * 2^n < Fintype.card (J → B) * 2^n := by
    calc
      _ ≤ (∑ U ∈ S, ∑ x : J → B, score (A ∘ x) n univ (U \ Z)) * 2^n :=
        Nat.mul_le_mul_right _ hh
      _ ≤ ∑ _ ∈ S, Fintype.card (J → B) := by
        rw [sum_mul]
        exact sum_le_sum fun U _ => score_bound A ha hq n univ (U \ Z)
      _ < _ := by
        rw [sum_const,smul_eq_mul,mul_comm S.card]
        exact Nat.mul_lt_mul_of_pos_left hs Fintype.card_pos
  exact lt_irrefl _ hlt

#print axioms choose_switches

end LogRank.MixedSampling
