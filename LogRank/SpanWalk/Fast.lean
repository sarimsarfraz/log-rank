module
public import LogRank.SpanWalk.Tests

/-! Faster search when one test is itself a short protocol. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


variable {P : I → X → Y → Prop} {key : I → ℕ} {J : Finset I}

def Cheap (P : I → X → Y → Prop) (c : ℕ) : Prop :=
  ∀ i S T, ∃ U ⊆ S, ∃ V ⊆ T, mass S T (P i) ≤ 2^c*(U.card*V.card) ∧
    ∀ x ∈ U, ∀ y ∈ V, P i x y

def uniformCost (a c : ℕ) := 3*a+2+a+c

lemma uniform (hd : TestRanks P a) (hc : Cheap P c) (hj : J.card ≤ 2^a)
    (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ V ⊆ T, Large S T U V (uniformCost a c) ∧
      ((∀ x ∈ U, ∀ y ∈ V, ¬ Occurs P J x y) ∨
       ∃ i ∈ J, ∀ x ∈ U, ∀ y ∈ V, P i x y) := by
  by_cases h : 2^(3*a+2)*mass S T (Occurs P J) ≤ S.card*T.card
  · rw [pow_add,mul_comm (2^(3*a))] at h
    obtain ⟨U,hu,V,hv,hg,hq⟩ := clear (hd.detect hj) (by positivity) h
    exact ⟨U,hu,V,hv,(show Large S T U V 2 from hg).mono
      (by unfold uniformCost; omega),Or.inl hq⟩
  have ht : ∃ i ∈ J, S.card*T.card ≤ 2^(3*a+2+a)*mass S T (P i) := by
    by_contra! hn
    exact h (spread (I := J) P (fun _ _ _ _ he => he) hj (fun i hi => (hn i hi).le))
  obtain ⟨i,hi,ht⟩ := ht
  obtain ⟨U,hu,V,hv,hg,hp⟩ := hc i S T
  refine ⟨U,hu,V,hv,?_,Or.inr ⟨i,hi,hp⟩⟩
  unfold Large uniformCost
  rw [pow_add,mul_assoc]
  exact ht.trans (Nat.mul_le_mul_left _ hg)

def Selected (P : I → X → Y → Prop) (key : I → ℕ) (J : Finset I)
    (S : Finset X) (T : Finset Y) : Prop :=
  (∀ x ∈ S, ∀ y ∈ T, ¬Occurs P J x y) ∨
    ∃ i ∈ J, (∀ x ∈ S, ∀ y ∈ T, P i x y) ∧ Before P key J i S T

lemma first (hd : TestRanks P a) (hc : Cheap P c) (hj : J.card ≤ 2^a)
    (hn : J.card ≤ 2^n) (key : I → ℕ) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ V ⊆ T, Large S T U V ((n+1)*uniformCost a c) ∧ Selected P key J U V := by
  induction n generalizing J S T with
  | zero =>
    obtain ⟨U,hu,V,hv,hg,hq⟩ := uniform hd hc hj S T
    refine ⟨U,hu,V,hv,by simpa using hg,?_⟩
    rcases hq with h|⟨i,hi,h⟩
    · exact Or.inl h
    refine Or.inr ⟨i,hi,h,?_⟩
    intro j hj he
    have heq := card_le_one.mp (by simpa using hn : J.card ≤ 1) j hj i hi
    exact False.elim (he.ne (congrArg key heq))
  | succ n ih =>
    obtain ⟨L,hL,hl,hr,ho⟩ := half J key hn
    have hj' := (card_le_card hL).trans hj
    obtain ⟨A,hA,B,hB,hg,hq⟩ := uniform hd hc hj' S T
    rw [Nat.succ_mul,add_comm]
    rcases hq with h|⟨i,hi,h⟩
    · obtain ⟨U,hu,V,hv,hh,hf⟩ :=
        ih ((card_le_card sdiff_subset).trans hj) hr A B
      refine ⟨U,hu.trans hA,V,hv.trans hB,hg.trans hh,?_⟩
      have h' : ∀ x ∈ U, ∀ y ∈ V, ¬Occurs P L x y :=
        fun x hx y hy => h x (hu hx) y (hv hy)
      rcases hf with hq|⟨j,hj,he,hb⟩
      · left
        rintro x hx y hy ⟨i,hi,he⟩
        by_cases hi' : i ∈ L
        · exact h' x hx y hy ⟨i,hi',he⟩
        exact hq x hx y hy ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩,he⟩
      exact Or.inr ⟨j,sdiff_subset hj,he,hb.late h'⟩
    obtain ⟨U,hu,V,hv,hh,hf⟩ := ih hj' hl A B
    refine ⟨U,hu.trans hA,V,hv.trans hB,hg.trans hh,?_⟩
    rcases hf with hq|⟨j,hj,he,hb⟩
    · exact Or.inl fun x hx y hy =>
        False.elim (hq x hx y hy ⟨i,hi,h x (hu hx) y (hv hy)⟩)
    exact Or.inr ⟨j,hL hj,he,hb.early hj ho⟩

theorem fast [Fintype X] [Fintype Y] [Fintype I] (hd : TestRanks P a) (hc : Cheap P c)
    (key : I → ℕ) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ V ⊆ T, Large S T U V ((a+1)*uniformCost a c) ∧
      ((∀ x ∈ U, ∀ y ∈ V, ∀ i, ¬P i x y) ∨
       ∃ i, (∀ x ∈ U, ∀ y ∈ V, P i x y) ∧
         ∀ j, key j < key i → ∀ x ∈ U, ∀ y ∈ V, ¬P j x y) := by
  obtain ⟨J,hJ,hmin⟩ := hd.reduce key
  obtain ⟨U,hu,V,hv,hg,hf⟩ := first hd hc hJ hJ key S T
  refine ⟨U,hu,V,hv,hg,?_⟩
  rcases hf with h|⟨i,_,he,hb⟩
  · exact Or.inl (hmin.none h)
  exact Or.inr ⟨i,he,hmin.before hb⟩

end LogRank.SpanWalk
