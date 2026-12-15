module
public import LogRank.PPTTwins.Position

/-! The forgotten coordinates consist of all unused sites and the opposite choices at the sampled sites. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Twin
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

variable (e : Picks R S) (b : Bits R)
    (x y : System A (Flagged B) S × System A (Flagged B) S)

abbrev pick (v : System A (Flagged B) S) := ((Sites.split A (Flagged B) e).symm v).1

abbrev extra (v : System A (Flagged B) S) := ((Sites.split A (Flagged B) e).symm v).2

lemma chosen :
    pick (tag e b) ((joined A B S).symm x).1 =
      Sites.flip A B b (Sites.mix b (pick e x.1) (pick e x.2)) := by
  refine Prod.ext rfl ?_
  funext j r
  change Sum.elim (x.1.2 j) (Flags.flip (B j) ∘ x.2.2 j) (tag e b j r) = _
  rw [tag_apply,flip_apply]
  cases hb : b j r <;> simp [pick,Sites.mix,split_symm,hb]

lemma opposite (j : X) (r : R j) :
    (Sites.mix b (pick e x.2) (pick e x.1)).2 j r =
      (branch (!(b j r)) x).2 j (e j r) := by
  change (if b j r then x.1.2 j (e j r) else x.2.2 j (e j r)) = _
  cases hb : b j r <;> rfl

lemma other_side (j : X) (r : R j) :
    side (e j r) (!(b j r)) ∉ Set.range (tag e b j) := by
  rintro ⟨t,h⟩
  obtain ⟨ht,hb⟩ := (side_eq _ _ _ _).mp h
  have hh := (e j).injective ht
  subst t
  simp at hb

lemma outside (j : X) (s : S j) (c : Bool) (hs : s ∉ Set.range (e j)) :
    side s c ∉ Set.range (tag e b j) := by
  rintro ⟨r,hr⟩
  exact hs ⟨r,((side_eq _ _ _ _).mp hr).1⟩

lemma omitted :
    (extra (tag e b) ((joined A B S).symm x).1,x.2.1) =
      (extra (tag e b) ((joined A B S).symm y).1,y.2.1) ↔
    Sites.mix b (pick e x.2) (pick e x.1) = Sites.mix b (pick e y.2) (pick e y.1) ∧
    extra e x.1 = extra e y.1 ∧ extra e x.2 = extra e y.2 := by
  constructor
  · intro h
    obtain ⟨hr,ha⟩ := Prod.mk.inj h
    have hh (j : X) (s : S j) (c : Bool) (hs : side s c ∉ Set.range (tag e b j)) :=
      (value j s c x y).mp (congrFun (congrFun hr j) ⟨side s c,hs⟩)
    refine ⟨Prod.ext ha ?_,funext fun j => funext fun s =>
      hh j s.val false (outside e b j s.val false s.property),funext fun j => funext fun s =>
      hh j s.val true (outside e b j s.val true s.property)⟩
    funext j r
    rw [opposite,opposite]
    exact hh _ _ _ (other_side e b j r)
  · rintro ⟨hm,h₁,h₂⟩
    have ha := congrArg Prod.fst hm
    refine Prod.ext ?_ ha
    have hh (j : X) (s : S j) (c : Bool) (hs : side s c ∉ Set.range (tag e b j)) :
        ((joined A B S).symm x).1.2 j (side s c) = ((joined A B S).symm y).1.2 j (side s c) := by
      apply (value j s c x y).mpr
      by_cases hr : s ∈ Set.range (e j)
      · obtain ⟨r,rfl⟩ := hr
        have hc : c ≠ b j r := by rintro rfl; exact hs ⟨r,rfl⟩
        have hn : c = !(b j r) := by cases c <;> cases ht : b j r <;> simp [ht] at *
        rw [hn,← opposite,← opposite,hm]
      · cases c
        · exact congrFun (congrFun h₁ j) ⟨s,hr⟩
        · exact congrFun (congrFun h₂ j) ⟨s,hr⟩
    funext j t
    rcases t with ⟨s,hs⟩
    cases s with
    | inl s => exact hh j s false hs
    | inr s => exact hh j s true hs

end LogRank.PPT.Twin
