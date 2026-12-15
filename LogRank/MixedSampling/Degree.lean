module

public import LogRank.MixedSampling.Switch
public import LogRank.MixedSampling.Bernoulli

/-!
# Short adaptive switch paths give low-degree averages
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

open Polynomial
variable {I J : Type} [DecidableEq I] [DecidableEq J]

lemma diff_covered (U A B : Finset I) : U ⊆ A ∪ B ↔ U \ A ⊆ B := by
  constructor
  · intro h i hi
    exact (mem_union.mp (h (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  intro h i hi
  by_cases he : i ∈ A
  · exact mem_union_left _ he
  exact mem_union_right _ (h (mem_sdiff.mpr ⟨hi,he⟩))

def cover (A : J → Finset I) (U : Finset I) (L : Finset J) : ℝ :=
  if U ⊆ L.biUnion A then 1 else 0

lemma cover_step (A : J → Finset I) (U : Finset I) (j : J) (L : Finset J) :
    cover A U (insert j L) = cover A (U \ A j) L := by
  simp only [cover,biUnion_insert,diff_covered]

lemma branch_degree {f g : Polynomial ℝ} {n : ℕ}
    (hf : f.natDegree < n) (hg : g.natDegree < n) :
    ((1-X) * f + X * g).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  refine natDegree_add_le_of_degree_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  · have h : (1-X : Polynomial ℝ).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    omega
  rw [natDegree_X]
  omega

theorem score_degree (A : J → Finset I) (n : ℕ) (K : Finset J) (U : Finset I)
    (h : score A n K U = 0) : (mean K (cover A U)).natDegree < n := by
  induction n generalizing K U with
  | zero => simp [score] at h
  | succ n ih =>
    rcases U.eq_empty_or_nonempty with rfl|hn
    · rw [show cover A ∅ = fun _ => 1 by ext; simp [cover],mean_const]
      simp
    by_cases he : ∃ j ∈ K, hn.choose ∈ A j
    · obtain ⟨j,hj,hh⟩ := he
      rw [score,dite_eq_left hn] at h
      have hj' := sum_eq_zero_iff.mp h j hj
      rw [ite_eq_left hh,Nat.add_eq_zero_iff] at hj'
      have hs := mean_insert (cover A U) (notMem_erase j K)
      rw [insert_erase hj] at hs
      simp_rw [cover_step] at hs
      rw [hs]
      exact branch_degree (ih _ _ hj'.1) (ih _ _ hj'.2)
    have h0 : mean K (cover A U) = mean K (fun _ => 0) := by
      apply mean_congr
      intro L hL
      apply ite_eq_right
      intro hu
      obtain ⟨j,hj,h'⟩ := mem_biUnion.mp (hu hn.choose_spec)
      exact he ⟨j,hL hj,h'⟩
    rw [h0,mean_const]
    simp

lemma mean_linear {U : Type} (S : Finset U) (c : U → ℝ) (b : ℝ)
    (f : U → Finset J → ℝ) (K : Finset J) :
    mean K (fun L => b + ∑ u ∈ S, c u * f u L) = C b + ∑ u ∈ S, C (c u) * mean K (f u) := by
  conv_rhs => lhs; rw [← mean_const K b]
  unfold mean
  simp only [map_add,map_sum,map_mul,add_mul,sum_mul,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def switched (S : Finset (Finset I)) (c : Finset I → ℝ) (b : ℝ)
    (Z : Finset I) (A : J → Finset I) (L : Finset J) : ℝ :=
  value S c b (Z ∪ L.biUnion A)

omit [DecidableEq J] in
lemma switched_eq (S : Finset (Finset I)) (c : Finset I → ℝ) (b : ℝ)
    (Z : Finset I) (A : J → Finset I) :
    switched S c b Z A = fun L => b + ∑ U ∈ S, c U * cover A (U \ Z) L := by
  funext L
  rw [switched,value,sum_filter]
  congr 1
  refine sum_congr rfl fun U _ => ?_
  simp only [cover,diff_covered,mul_ite,mul_one,mul_zero]

theorem switched_degree (S : Finset (Finset I)) (c : Finset I → ℝ) (b : ℝ)
    (Z : Finset I) (A : J → Finset I) (K : Finset J) {d : ℕ}
    (hs : ∀ U ∈ S, score A (d+1) K (U \ Z) = 0) :
    (mean K (switched S c b Z A)).natDegree ≤ d := by
  rw [switched_eq,mean_linear]
  refine natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ ?_)
  exact fun U hU => (natDegree_C_mul_le _ _).trans
    (Nat.le_of_lt_succ (score_degree A _ _ _ (hs U hU)))

#print axioms switched_degree

end LogRank.MixedSampling
