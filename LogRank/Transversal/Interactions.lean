module

public import LogRank.Transversal.Parity
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Realizing the pairwise sign constraints over blocks of two bits
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type} [Fintype I]

open MvPolynomial

abbrev Terms (I : Type) := I → I → Fin 3 → Fin 3 → Bit
abbrev Cube (I : Type) := I × Bool → Bit
abbrev Poly (I : Type) := MvPolynomial (I × Bool) Bit

/-- Incidence of a pair inside the triple. Every nonzero block of two bits
gives exactly two selected coordinates. -/
def incidence (i : I) (a : Fin 3) : Poly I :=
  if a = 0 then MvPolynomial.X (i,false)
  else if a = 1 then MvPolynomial.X (i,true)
  else MvPolynomial.X (i,false) + MvPolynomial.X (i,true)

def edge (q : Terms I) (i j : I) : Poly I :=
  ∑ a, incidence i a * ∑ b, incidence j b * C (q i j a b)

def divergence (q : Terms I) (i : I) : Poly I := ∑ j, (edge q i j + edge q j i)

def cross (q : Terms I) (u v : I → Fin 3) (i j : I) : Bit :=
  (q i j (u i) (u j) + q i j (u i) (v j)) + (q i j (v i) (u j) + q i j (v i) (v j))

omit [Fintype I] in
lemma pair_of_block (x : Cube I) (i : I) (hi : ¬blockZero x i) :
    ∃ a b : Fin 3, a ≠ b ∧ ∀ f : Fin 3 → Bit,
      (∑ c, eval x (incidence i c) * f c) = f a + f b := by
  rcases bit_cases (x (i,false)) with hs|hs <;> rcases bit_cases (x (i,true)) with ht|ht
  · exact False.elim (hi fun j => by cases j; exact hs; exact ht)
  · exact ⟨1,2,by decide,fun f => by simp [Fin.sum_univ_three,incidence,hs,ht]⟩
  · exact ⟨0,2,by decide,fun f => by simp [Fin.sum_univ_three,incidence,hs,ht]⟩
  exact ⟨0,1,by decide,fun f => by
    simp [Fin.sum_univ_three,incidence,hs,ht,CharTwo.add_self_eq_zero]⟩

omit [Fintype I] in
lemma incidence_degree (i : I) (a : Fin 3) : (incidence i a).totalDegree ≤ 1 := by
  unfold incidence
  split_ifs
  · simp
  · simp
  exact (totalDegree_add _ _).trans (by simp)

omit [Fintype I] in
lemma degree_sum {A : Type} [Fintype A] (v : A → Poly I) (n : ℕ)
    (h : ∀ a, (v a).totalDegree ≤ n) : (∑ a, v a).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => h a)

omit [Fintype I] in
lemma edge_degree (q : Terms I) (i j : I) : (edge q i j).totalDegree ≤ 2 := by
  refine degree_sum _ 2 fun a => (totalDegree_mul _ _).trans ?_
  refine Nat.add_le_add (incidence_degree i a) (degree_sum _ 1 fun b => ?_)
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,add_zero]; exact incidence_degree j b)

lemma divergence_degree (q : Terms I) (i : I) :
    (divergence q i).totalDegree ≤ Fintype.card Bool := by
  rw [Fintype.card_bool]
  exact degree_sum _ _ fun j => (totalDegree_add _ _).trans
    (max_le (edge_degree q i j) (edge_degree q j i))

lemma divergence_local (q : Terms I) (x : Cube I) (i : I) (h : blockZero x i) :
    eval x (divergence q i) = 0 := by
  have he (a) : eval x (incidence i a) = 0 := by
    unfold incidence
    split_ifs <;> simp [h _]
  simp [divergence,edge,he]

lemma divergence_total (q : Terms I) (x : Cube I) :
    ∑ i, eval x (divergence q i) = 0 := by
  simp only [divergence,map_sum,map_add,sum_add_distrib]
  rw [sum_comm]
  exact CharTwo.add_self_eq_zero _

theorem balanced_pairs (q : Terms I) :
    ∃ u v : I → Fin 3, (∀ i, u i ≠ v i) ∧ ∀ i,
      ∑ j, (cross q u v i j + cross q u v j i) = 0 := by
  obtain ⟨x,hx⟩ := supported_exists (divergence q) (divergence_local q)
    (divergence_total q) (divergence_degree q)
  choose u v hn hs using fun i => pair_of_block x i (hx i).1
  have he (i j : I) : eval x (edge q i j) = cross q u v i j := by
    simp only [edge,map_sum,map_mul,eval_C]
    rw [hs i,hs j,hs j]
    rfl
  refine ⟨u,v,hn,fun i => ?_⟩
  simpa only [divergence,map_sum,map_add,he] using (hx i).2

#print axioms balanced_pairs

end LogRank.Transversal
