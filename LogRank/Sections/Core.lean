module
public import LogRank.Sections.Centralizer
public import LogRank.Interaction.Solvable.Core

/-!
# An elementary self-centralizing product

Take a maximal product of a normal subgroup of class at most two and
a stable family of mutually commuting perfect components. A violation
of self-centralization either enlarges the first subgroup or contributes
a new orbit of components. No classification theorem is used.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

variable {P C N L K : Subgroup G} {s t : Finset (Subgroup G)}

structure Core (C : Subgroup G) (s : Finset (Subgroup G)) : Prop where
  normal : C.Normal
  classTwo : ⁅C,C⁆ ≤ centralizer C
  stable : Stable s
  commute : Commutes s
  components : ∀ L ∈ s, Component L
  central : Joined s ≤ centralizer C

lemma joined_union (s t : Finset (Subgroup G)) :
    Joined (s ∪ t) = Joined s ⊔ Joined t := by
  refine le_antisymm (joined_le ?_) (sup_le (joined_mono subset_union_left)
    (joined_mono subset_union_right))
  intro L h
  rcases mem_union.mp h with h|h
  · exact (le_joined h).trans le_sup_left
  exact (le_joined h).trans le_sup_right

lemma Commutes.union (hs : Commutes s) (ht : Commutes t) (hh : Joined s ≤ centralizer (Joined t)) :
    Commutes (s ∪ t) := by
  intro A ha K hk he
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hk with hk|hk
  · exact hs A ha K hk he
  · exact ((le_joined ha).trans hh).trans (centralizer_le (le_joined hk))
  · exact ((le_joined ha).trans (le_centralizer_iff.mp hh)).trans (centralizer_le (le_joined hk))
  exact ht A ha K hk he

lemma Core.empty (G : Type) [Group G] : Core (⊥ : Subgroup G) ∅ := by
  refine ⟨inferInstance,by simp,?_,?_,?_,?_⟩ <;> simp [Stable,Commutes,Joined]

lemma Core.product_normal (h : Core C s) : (C ⊔ Joined s).Normal := by
  let _ := h.normal
  let _ := h.stable.normal
  infer_instance

lemma central_sup (h : L ≤ centralizer C) (k : L ≤ centralizer K) :
    L ≤ centralizer (C ⊔ K : Subgroup G) :=
  le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp h) (le_centralizer_iff.mp k))

lemma Core.enlarge [N.Normal] (h : Core C s) (hn : N ≤ centralizer (C ⊔ Joined s : Subgroup G))
    (hd : ⁅N,N⁆ ≤ C ⊔ Joined s) : Core (C ⊔ N) s := by
  let _ := h.normal
  have hc : N ≤ centralizer C := hn.trans (centralizer_le (show C ≤ C ⊔ Joined s from le_sup_left))
  have he : N ≤ centralizer (Joined s) :=
    hn.trans (centralizer_le (show Joined s ≤ C ⊔ Joined s from le_sup_right))
  refine ⟨inferInstance,?_,h.stable,h.commute,h.components,
    central_sup h.central (le_centralizer_iff.mp he)⟩
  have h₁ := commutator_eq_bot_iff_le_centralizer.mpr hc
  have h₂ := commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp hc)
  rw [commutator_sup_right,commutator_sup_left,commutator_sup_left,h₁,h₂,sup_bot_eq,bot_sup_eq]
  exact sup_le (central_sup h.classTwo ((derived_le C).trans (le_centralizer_iff.mp hc)))
    (central_sup ((derived_le N).trans hc) (hd.trans (le_centralizer_iff.mp hn)))

variable [Finite G]

lemma Core.add_orbit (h : Core C s) (hn : N ≤ centralizer (C ⊔ Joined s : Subgroup G))
    (hl : Layer N) (ha : Atom N L) : Core C (s ∪ orbit L) := by
  have hc : N ≤ centralizer C := hn.trans (centralizer_le (show C ≤ C ⊔ Joined s from le_sup_left))
  have he : N ≤ centralizer (Joined s) :=
    hn.trans (centralizer_le (show Joined s ≤ C ⊔ Joined s from le_sup_right))
  refine ⟨h.normal,h.classTwo,h.stable.union (orbit_stable _),
    h.commute.union (ha.commutes hl) ?_,?_,?_⟩
  · rw [ha.join hl]
    exact le_centralizer_iff.mp he
  · intro K hk
    exact (mem_union.mp hk).elim (h.components _) (fun hu => (ha.member hl hu).component hl)
  rw [joined_union,ha.join hl]
  exact sup_le h.central hc

lemma witness [P.Normal] (he : ¬ centralizer P ≤ P) :
    ∃ N : Subgroup G, N.Normal ∧ N ≤ centralizer P ∧ ¬ N ≤ P ∧ (⁅N,N⁆ ≤ P ∨ Layer N) := by
  let _ : Finite (Subgroup G) := Finite.of_injective
    (fun U : Subgroup G => (U : Set G)) SetLike.coe_injective
  let T : Set (Subgroup G) := {N | N.Normal ∧ N ≤ centralizer P ∧ ¬ N ≤ P}
  obtain ⟨N,⟨hn,hl,hu⟩,hmin⟩ := T.toFinite.exists_minimal
    (show T.Nonempty from ⟨centralizer P,inferInstance,le_rfl,he⟩)
  let _ := hn
  refine ⟨N,hn,hl,hu,?_⟩
  have hs (J : Subgroup G) (hj : J.Normal) (ht : J < N) : J ≤ P :=
    Classical.byContradiction fun h =>
      ht.not_ge (hmin (show J ∈ T from ⟨hj,ht.le.trans hl,h⟩) ht.le)
  rcases (derived_le N).eq_or_lt with h|h
  · exact Or.inr ⟨hn,fun hh => hu (h.ge.trans
      ((commutator_eq_bot_iff_le_centralizer.mpr hh).le.trans bot_le)),h,
      fun J hj ht => (hs J hj ht).trans (le_centralizer_iff.mp hl)⟩
  exact Or.inl (hs _ inferInstance h)

theorem self_centralizing (G : Type) [Group G] [Finite G] :
    ∃ (C : Subgroup G) (s : Finset (Subgroup G)), Core C s ∧
      centralizer (C ⊔ Joined s : Subgroup G) ≤ C ⊔ Joined s := by
  let _ : Finite (Subgroup G) := Finite.of_injective
    (fun U : Subgroup G => (U : Set G)) SetLike.coe_injective
  let T : Set (Subgroup G) := {P | ∃ C s, Core C s ∧ P = C ⊔ Joined s}
  obtain ⟨_,⟨C,s,h,rfl⟩,hmax⟩ := T.toFinite.exists_maximal
    (show T.Nonempty from ⟨_,_,_,Core.empty G,rfl⟩)
  let _ := h.product_normal
  refine ⟨C,s,h,?_⟩
  by_contra he
  obtain ⟨N,hn,hl,hu,hcase⟩ := witness he
  let _ := hn
  apply hu
  rcases hcase with hd|ha
  · exact (show N ≤ C ⊔ N ⊔ Joined s from le_sup_of_le_left le_sup_right).trans
      (hmax (show C ⊔ N ⊔ Joined s ∈ T from ⟨_,_,h.enlarge hl hd,rfl⟩)
        (sup_le_sup_right le_sup_left _))
  obtain ⟨L,hL⟩ := ha.atom
  have hk : C ⊔ Joined s ⊔ N ∈ T :=
    ⟨_,_,h.add_orbit hl ha hL,by rw [joined_union,hL.join ha,sup_assoc]⟩
  exact le_sup_right.trans (hmax hk le_sup_left)

end LogRank.Sections
