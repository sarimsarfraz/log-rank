module
public import LogRank.MixedAnd.Gates.Spec
public import LogRank.MixedAnd.PrivateDegree.Sign

/-!
# Product degree for disjoint Boolean gates

A term depends only on its constrained coordinates. Disjointness makes
a union equal to the pointwise sum of its zero-one indicators. Negation
preserves the same degree bound by negating the sign expansion.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset PrivateDegree
open scoped Classical

variable {I J : Type} {d : ℕ} {f : Cube I → Bool}

abbrev HasDegree (f : Cube I → Bool) (d : ℕ) := Degree (T := fun _ : I => Bool) f d

def Local (g : Cube I → ℝ) (S : Finset I) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → g x = g y

def Expansion (p : Cube I → ℝ) (d : ℕ) :=
  ∃ (A : Type) (_ : Fintype A) (g : A → Cube I → ℝ),
    (∀ x, p x = ∑ a, g a x) ∧ ∀ a, ∃ S, S.card ≤ d ∧ Local (g a) S

lemma degree_iff : HasDegree f d ↔ Expansion (fun x => bit (f x)) d := by
  constructor
  · rintro ⟨m,g,hg,hs⟩
    exact ⟨Fin m,inferInstance,g,hg,hs⟩
  rintro ⟨A,_,g,hg,hs⟩
  let e := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A,fun i => g (e i),fun x => ?_,fun i => hs (e i)⟩
  exact (hg x).trans (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

lemma negate (h : HasDegree f d) : HasDegree (fun x => !(f x)) d := by
  obtain ⟨m,g,hg,hs⟩ := sign_degree_iff.mpr h
  refine sign_degree_iff.mp ⟨m,fun j x => -(g j x),?_,?_⟩
  · intro x
    rw [sum_neg_distrib,← hg]
    cases hx : f x <;> norm_num [sign,hx]
  intro j
  obtain ⟨S,hS,hj⟩ := hs j
  exact ⟨S,hS,fun x y h => congrArg Neg.neg (hj x y h)⟩

lemma Term.degree (h : Term f d) : HasDegree f d := by
  obtain ⟨S,hS,v,he⟩ := h
  refine degree_iff.mpr ⟨Unit,inferInstance,fun _ x => bit (f x),by simp,fun _ => ⟨S,hS,?_⟩⟩
  intro x y hxy
  have h : f x = true ↔ f y = true := by
    rw [he,he]
    exact ⟨fun h i hi => (hxy i hi).symm.trans (h i hi),
      fun h i hi => (hxy i hi).trans (h i hi)⟩
  simp [bit,h]

lemma DisjointOr.degree {K : Finset J} {G : J → Cube I → Bool}
    (h : DisjointOr f K G) (hd : ∀ j ∈ K, HasDegree (G j) d) : HasDegree f d := by
  choose m g hg hs using fun j : K => hd j.val j.property
  refine degree_iff.mpr ⟨Σ j : K, Fin (m j),inferInstance,fun a => g a.1 a.2,
    fun x => ?_,fun a => hs a.1 a.2⟩
  rw [Fintype.sum_sigma]
  simp_rw [← hg]
  cases hx : f x with
  | false =>
    have hz (j : K) : G j.val x = false := by
      by_contra! hn
      exact Bool.false_ne_true (hx.symm.trans ((h x).1.mpr
        ⟨j.val,j.property,Bool.eq_true_of_not_eq_false hn⟩))
    simp [hz,bit]
  | true =>
    obtain ⟨j,hj,he⟩ := (h x).1.mp hx
    rw [sum_eq_single_of_mem (⟨j,hj⟩ : K) (mem_univ _)]
    · simp [he]
    intro k _ hne
    have hn : G k.val x ≠ true :=
      fun h' => hne (Subtype.ext ((h x).2 _ k.property _ hj h' he))
    simp [bit,hn]

theorem DisjointDNF.degree (h : DisjointDNF f d) : HasDegree f d := by
  obtain ⟨J,K,G,hor,ht⟩ := h
  exact hor.degree fun j hj => (ht j hj).degree

theorem NegativeGates.degree (h : NegativeGates f d) : HasDegree f d := by
  obtain ⟨J,K,G,hor,ht⟩ := h
  exact hor.degree fun j hj => by simpa using negate (ht j hj).degree

end LogRank.Gates
