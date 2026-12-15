module
public import LogRank.SpanWalk.Search

/-! Two ranks suffice for searching ordered algebraic tests. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


variable {P : I → X → Y → Prop} {key : I → ℕ} {J L : Finset I}

/-- The first bound concerns tests as rows, indexed against pairs.
The second concerns one test at a time, with the parties as row and column. -/
def TestRanks (P : I → X → Y → Prop) (a : ℕ) : Prop :=
  ∃ g : I → X → Y → ℝ,
    Factors (fun i (z : X × Y) => g i z.1 z.2) (2^a) ∧
    (∀ i, Factors (g i) (2^a)) ∧ ∀ i x y, P i x y ↔ g i x y ≠ 0

def Preserves (P : I → X → Y → Prop) (key : I → ℕ) (J : Finset I) : Prop :=
  ∀ i x y, P i x y → ∃ j ∈ J, key j ≤ key i ∧ P j x y

theorem TestRanks.detect (h : TestRanks P a) (hc : J.card ≤ 2^a) :
    Detected (Occurs P J) (2^(3*a)) := by
  obtain ⟨g,_,hf,he⟩ := h
  refine ⟨fun x y => ∑ i ∈ J, g i x y ^ 2,?_,?_⟩
  · have ht := Factors.total J (fun i x y => g i x y * g i x y)
      (fun i _ => (hf i).mul (hf i))
    simp only [sq]
    refine ht.relax ?_
    apply le_trans (Nat.mul_le_mul_right _ hc)
    rw [← pow_add,← pow_add,show a+(a+a) = 3*a by omega]
  intro x y
  have hz := sum_eq_zero_iff_of_nonneg (s := J) (f := fun i => g i x y ^ 2)
    (fun _ _ => sq_nonneg _)
  simp only [ne_eq,hz,sq_eq_zero_iff]
  exact ⟨fun ⟨i,hi,hh⟩ z => (he i x y).mp hh (z i hi),fun hh => by
    by_contra hn
    exact hh fun i hi => not_ne_iff.mp fun ht => hn ⟨i,hi,(he i x y).mpr ht⟩⟩

theorem TestRanks.reduce [Fintype X] [Fintype Y] [Fintype I]
    (h : TestRanks P a) (key : I → ℕ) :
    ∃ J : Finset I, J.card ≤ 2^a ∧ Preserves P key J := by
  obtain ⟨g,hg,_,he⟩ := h
  obtain ⟨J,hc,hs⟩ := sparse hg key
  refine ⟨J,hc,fun i x y hp => ?_⟩
  obtain ⟨j,hj,hk,ht⟩ := hs i (x,y) ((he i x y).mp hp)
  exact ⟨j,hj,hk,(he j x y).mpr ht⟩

lemma Preserves.before (h : Preserves P key J) {i : I} (hb : Before P key J i S T) :
    ∀ j, key j < key i → ∀ x ∈ S, ∀ y ∈ T, ¬P j x y := by
  intro j hj x hx y hy hp
  obtain ⟨u,hu,hle,ht⟩ := h j x y hp
  exact hb u hu (hle.trans_lt hj) x hx y hy ht

lemma Preserves.none (h : Preserves P key J) (hq : ∀ x ∈ S, ∀ y ∈ T, ¬Occurs P J x y) :
    ∀ x ∈ S, ∀ y ∈ T, ∀ i, ¬P i x y := by
  intro x hx y hy i hp
  obtain ⟨j,hj,_,hj'⟩ := h i x y hp
  exact hq x hx y hy ⟨j,hj,hj'⟩

def priorityCost (a : ℕ) := searchCost (3*a+2) (3*a) a

theorem locate [Fintype X] [Fintype Y] [Fintype I] (h : TestRanks P a)
    (key : I → ℕ) (hp : 0 < S.card*T.card) :
    (∃ U ⊆ S, ∃ V ⊆ T, Large S T U V 2 ∧ ∀ x ∈ U, ∀ y ∈ V, ∀ i, ¬P i x y) ∨
    ∃ i, ∃ U ⊆ S, ∃ V ⊆ T, S.card*T.card ≤ 2^(priorityCost a)*mass U V (P i) ∧
      ∀ j, key j < key i → ∀ x ∈ U, ∀ y ∈ V, ¬P j x y := by
  obtain ⟨J,hJ,hmin⟩ := h.reduce key
  by_cases hh : S.card*T.card ≤ 2^(3*a+2)*mass S T (Occurs P J)
  · obtain ⟨i,_,U,hu,V,hv,he,hb⟩ :=
      seek hJ (fun _ hl => h.detect ((card_le_card hl).trans hJ)) hp hh key
    exact Or.inr ⟨i,U,hu,V,hv,he,hmin.before hb⟩
  rw [pow_add, mul_comm (2^(3*a))] at hh
  obtain ⟨U,hu,V,hv,hg,hq⟩ := clear (h.detect hJ) (by positivity) (le_of_not_ge hh)
  exact Or.inl ⟨U,hu,V,hv,hg,hmin.none hq⟩

end LogRank.SpanWalk
