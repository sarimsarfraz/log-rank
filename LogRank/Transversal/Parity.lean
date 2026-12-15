module

public import LogRank.Transversal.Spec
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# A blockwise Chevalley–Warning parity theorem
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type} [Fintype I]

open MvPolynomial
variable {J : Type} [Fintype J]

lemma bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  have h : a.val < 2 := a.val_lt
  have he : (a.val : Bit) = a := ZMod.natCast_zmod_val a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h0|h1
  · left; rwa [h0,Nat.cast_zero,eq_comm] at he
  · right; rwa [h1,Nat.cast_one,eq_comm] at he

def blockZero (x : I × J → Bit) (i : I) : Prop := ∀ j, x (i,j) = 0

def vanish (J : Type) [Fintype J] (i : I) : MvPolynomial (I × J) Bit :=
  ∏ j, (1 - MvPolynomial.X (i,j))

omit [Fintype I] in
lemma eval_vanish (x : I × J → Bit) (i : I) :
    eval x (vanish J i) = if blockZero x i then 1 else 0 := by
  simp only [vanish,map_prod,map_sub,map_one,eval_X]
  split_ifs with h
  · exact prod_eq_one fun j _ => by rw [h j,sub_zero]
  obtain ⟨j,hj⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ j) (by rw [(bit_cases _).resolve_left hj,sub_self])

omit [Fintype I] in
lemma vanish_degree (i : I) : (vanish J i).totalDegree ≤ Fintype.card J := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (sum_le_sum (g := fun _ => 1) fun _ _ => ?_).trans (by simp)
  exact (totalDegree_sub _ _).trans (by simp)

variable (Q : I → MvPolynomial (I × J) Bit)

def Supported (x : I × J → Bit) : Prop :=
  ∀ i, ¬blockZero x i ∧ eval x (Q i) = 0

variable (h₀ : ∀ x i, blockZero x i → eval x (Q i) = 0)
  (hsum : ∀ x, ∑ i, eval x (Q i) = 0)
  (hd : ∀ i, (Q i).totalDegree ≤ Fintype.card J)

include h₀ in
lemma indicator (x : I × J → Bit) :
    (∏ i, (1 - eval x (Q i) + eval x (vanish J i))) =
      if Supported Q x then 1 else 0 := by
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    rw [eval_vanish,ite_eq_right (h i).1,(h i).2,sub_zero,add_zero]
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ i)
  rw [eval_vanish]
  split_ifs with he
  · rw [h₀ x i he,sub_zero,CharTwo.add_self_eq_zero]
  rw [(bit_cases _).resolve_left (fun hz => hi ⟨he,hz⟩),sub_self,add_zero]

def piece (S : Finset I) (x : I × J → Bit) :=
  (∏ i ∈ S, (1 - eval x (Q i))) * ∏ i ∈ Sᶜ, eval x (vanish J i)

def reduced (S : Finset I) (i : I) :=
  (∏ a ∈ S.erase i, (1 - Q a)) * ∏ a ∈ Sᶜ, vanish J a

include h₀ hsum in
lemma remove_factor (x : I × J → Bit) (S : Finset I) {i : I} (hi : i ∈ S) :
    piece Q S x = eval x (reduced Q S i) := by
  unfold piece reduced
  rw [← mul_prod_erase S _ hi,map_mul,map_prod,map_prod,mul_assoc]
  simp only [map_sub,map_one]
  by_cases h : (∏ a ∈ S.erase i, (1 - eval x (Q a))) *
      (∏ a ∈ Sᶜ, eval x (vanish J a)) = 0
  · rw [h,mul_zero]
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h
  have he (a : I) (_ : a ∈ univ) (ha : a ≠ i) : eval x (Q a) = 0 := by
    by_cases hm : a ∈ S
    · have hn := prod_ne_zero_iff.mp hl a (mem_erase.mpr ⟨ha,hm⟩)
      exact (bit_cases _).resolve_right (fun hh => hn (by rw [hh,sub_self]))
    have hn := prod_ne_zero_iff.mp hr a (mem_compl.mpr hm)
    apply h₀ x a
    by_contra hz
    exact hn (by rw [eval_vanish,ite_eq_right hz])
  have hz := hsum x
  rw [sum_eq_single_of_mem i (mem_univ _) he] at hz
  rw [hz,sub_zero,one_mul]

variable [Nonempty J]

include hd in
lemma reduced_degree (S : Finset I) {i : I} (hi : i ∈ S) :
    (reduced Q S i).totalDegree < (Fintype.card Bit - 1) * Fintype.card (I × J) := by
  rw [ZMod.card,Fintype.card_prod,show 2 - 1 = 1 from rfl,one_mul]
  apply (totalDegree_mul _ _).trans_lt
  have hl : (∏ a ∈ S.erase i, (1 - Q a)).totalDegree ≤
      (S.erase i).card * Fintype.card J := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (sum_le_sum (g := fun _ => Fintype.card J) fun a _ => ?_).trans_eq (by simp)
    exact (totalDegree_sub _ _).trans (max_le (by simp) (hd a))
  have hr : (∏ a ∈ Sᶜ, vanish J a).totalDegree ≤
      Sᶜ.card * Fintype.card J := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (g := fun _ => Fintype.card J) (fun a _ => vanish_degree a)).trans_eq
      (by simp)
  refine (Nat.add_le_add hl hr).trans_lt ?_
  rw [← add_mul,card_compl]
  have h₁ := card_erase_add_one hi
  have h₂ := card_le_univ S
  exact Nat.mul_lt_mul_of_pos_right (by omega) Fintype.card_pos

include h₀ hsum hd in
lemma piece_nonempty (S : Finset I) (h : S.Nonempty) : ∑ x, piece Q S x = 0 := by
  obtain ⟨i,hi⟩ := h
  convert MvPolynomial.sum_eval_eq_zero _ (reduced_degree Q hd S hi) using 1
  exact sum_congr rfl fun x _ => remove_factor Q h₀ hsum x S hi

omit [Nonempty J] in
lemma piece_empty : ∑ x, piece Q ∅ x = 1 := by
  rw [sum_eq_single_of_mem (0 : I × J → Bit) (mem_univ _)]
  · simp [piece,vanish]
  intro x _ hx
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hx
  have hi : ¬blockZero x i := fun h => hij (h j)
  simp only [piece,prod_empty,one_mul,compl_empty]
  exact prod_eq_zero (mem_univ i) (by rw [eval_vanish,ite_eq_right hi])

include h₀ hsum hd in
theorem supported_sum : (∑ x, if Supported Q x then (1:Bit) else 0) = 1 := by
  simp_rw [← indicator Q h₀, Fintype.prod_add]
  change (∑ x, ∑ S, piece Q S x) = 1
  rw [sum_comm,sum_eq_single_of_mem ∅ (mem_univ _),piece_empty]
  intro S _ hS
  exact piece_nonempty Q h₀ hsum hd S (nonempty_iff_ne_empty.mpr hS)

include h₀ hsum hd in
theorem supported_odd : Odd (univ.filter (Supported Q)).card := by
  have h := supported_sum Q h₀ hsum hd
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  rw [Nat.odd_iff,← ZMod.val_natCast,h]
  rfl

include h₀ hsum hd in
/-- Every local system of equations Qᵢ=0 of degree at most the block size
has a full-support solution if Qᵢ vanishes on a zero ith block and their
sum vanishes pointwise. In fact the number of solutions is odd. -/
theorem supported_exists : ∃ x, Supported Q x := by
  by_contra! he
  have h := supported_sum Q h₀ hsum hd
  simp [he] at h

#print axioms supported_odd
#print axioms supported_exists

end LogRank.Transversal
