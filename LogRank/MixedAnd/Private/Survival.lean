module
public import LogRank.MixedAnd.Private.Counting
public import LogRank.MixedAnd.Private.History
public import LogRank.MixedAnd.Private.Isolation

/-!
# Survival would give too many disjoint sensitive blocks

For fixed choices at every other position, failure to extend is
charged to missing labels on the two sides. Failure of isolation
is charged to the loss from forcing the other supports to one.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd.Private
open Finset Function
open scoped Classical

variable {I X Y J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
  {S : Finset (Finset I)} {C : ℕ}

omit [DecidableEq I] [Fintype J] in
lemma rare_of_local {P : (J → S) → Prop} {j : J}
    (h : ∀ a : J → S, (∃ s, P (update a j s)) →
      ∃ D : Finset (Finset I), C * D.card ≤ 2*S.card ∧
        ∀ s, P (update a j s) → s.val ∈ D) : rare C j P := by
  intro a
  rw [Fintype.card_coe]
  by_cases he : ∃ s, P (update a j s)
  · obtain ⟨D,hd,hh⟩ := h a he
    refine le_trans (Nat.mul_le_mul_left _ ?_) hd
    exact card_le_card_of_injOn Subtype.val
      (fun s hs => hh s (mem_filter.mp hs).2) Subtype.val_injective.injOn
  push Not at he
  simp [he]

lemma outside_update (a : J → S) (j : J) (s : S) :
    outside (entry (update a j s)) j = outside (entry a) j := by
  apply biUnion_congr rfl
  intro i hi
  exact congrArg Subtype.val (update_of_ne (mem_erase.mp hi).1 s a)

def ratio (d q : ℕ) := 5 * length d q

lemma ratio_pos (d q : ℕ) : 0 < ratio d q :=
  Nat.mul_pos (by decide) (length_pos d q)

namespace State
variable {d q : ℕ} {P : X → Finset I} {f : X → Y → Bool} (N : State q P f)

def left (C : ℕ) : Side I X := ⟨N.U,fun s x => s ⊆ P x,N.bigL C⟩
def right (C : ℕ) : Side I Y := ⟨N.V,fun s y => N.c y s ≠ 0,N.bigR C⟩

def trial (C : ℕ) (E : Finset J) (a : J → N.S) :=
  (N.left C).seen E a ∧ (N.right C).seen E a

lemma rare_failure (E : Finset J) (j : J) (hj : j ∉ E) :
    rare C j (fun a => N.trial C E a ∧ ¬N.trial C (insert j E) a) := by
  apply rare_of_local
  rintro a ⟨s,⟨hl,hr⟩,_⟩
  let L := N.left C
  let R := N.right C
  have h₁ := L.prior_large (L.unchanged hj hl)
  have h₂ := R.prior_large (R.unchanged hj hr)
  let B := missing N.S (L.prior E a) L.hit
  let D := missing N.S (R.prior E a) R.hit
  have hb : C * B.card < N.S.card := h₁.1
  have hd : C * D.card < N.S.card := h₂
  refine ⟨B ∪ D,(Nat.mul_le_mul_left C (card_union_le ..)).trans ?_,?_⟩
  · rw [mul_add]
    omega
  intro u hu
  by_contra hn
  exact hu.2 ⟨L.extend hj (fun h => hn (mem_union_left _ h)),
    R.extend hj (fun h => hn (mem_union_right _ h))⟩

lemma rare_collision (j : J) :
    rare C j (fun a => N.trial C univ a ∧
      ¬Isolated N.S (outside (entry a) j) (entry a j)) := by
  apply rare_of_local
  rintro a ⟨s,⟨hl,_⟩,_⟩
  obtain ⟨U,hU,hu⟩ := (N.left C).last_large hl (univ.erase j)
  let W := outside (entry a) j
  have hw (x) (hx : x ∈ U) : W ⊆ P x := by
    apply biUnion_subset.mpr
    intro i hi
    have h : entry (update a j s) i ⊆ P x := hu x hx i hi
    simpa only [entry,update_of_ne (mem_erase.mp hi).1] using h
  have hm := hU.2 W hw
  refine ⟨N.S.filter fun u => ¬Isolated N.S W u,?_,?_⟩
  · have h := Nat.mul_le_mul_left C (count_bad N.S W)
    rw [mul_add,mul_left_comm C 2,mul_left_comm C 2] at h
    omega
  intro u hu
  have hn := hu.2
  rw [outside_update] at hn
  exact mem_filter.mpr ⟨u.property,by simpa only [W,entry,update_self] using hn⟩

lemma impossible (hS : N.S.card + 1 ≤ 2^d) (hp : 0 < N.S.card)
    (hl : ((N.left (ratio d q)).pool N.S (length d q) (length d q + 1)).Nonempty)
    (hr : ((N.right (ratio d q)).pool N.S (length d q) (length d q + 1)).Nonempty) :
    False := by
  let J := Fin (length d q)
  let C := ratio d q
  let := Finset.card_pos.mp hp |>.to_subtype
  have hc : 4 * Fintype.card J < C := by
    rw [Fintype.card_fin]
    unfold C ratio
    have := length_pos d q
    omega
  have h0 (a : J → N.S) : N.trial C ∅ a := by
    constructor
    · exact (N.left C).start (by simpa [J] using hl) a
    exact (N.right C).start (by simpa [J] using hr) a
  obtain ⟨a,⟨ha,hb⟩,hi⟩ := simultaneous (N.trial C (J := J))
    (fun j a => Isolated N.S (outside (entry a) j) (entry a j))
    hc h0 N.rare_failure N.rare_collision
  obtain ⟨x,hx,ht⟩ := (N.left C).last ha
  obtain ⟨y,hy,hn⟩ := (N.right C).last hb
  obtain ⟨R,hR,hv⟩ := N.bounded x hx y hy
  exact exclusion (entry a) (Fintype.card_fin _).symm hS hR hv
    (fun j => (a j).property) ht hn hi

end State
end LogRank.MixedAnd.Private
