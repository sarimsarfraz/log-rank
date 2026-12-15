module
public import Mathlib.GroupTheory.Frattini
public import Mathlib.Order.Preorder.Finite

/-!
# Minimal lifts have nilpotent kernel

We allow a quotient map on a subgroup N of the ambient group and a
prescribed subgroup U of N that still surjects. A minimal lift T inside
U has kernel contained in its Frattini subgroup.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G Q : Type} [Group G] [Group Q]

lemma kernel_le_frattini (p : G →* Q) (hp : Function.Surjective p)
    (hm : ∀ L : Subgroup G, L.map p = ⊤ → L = ⊤) : p.ker ≤ frattini G := by
  refine le_iInf fun L => le_iInf fun hL => ?_
  change IsCoatom L at hL
  by_contra h
  have he : L ⊔ p.ker = ⊤ :=
    hL.2 _ (lt_of_le_not_ge le_sup_left (fun hu => h (le_sup_right.trans hu)))
  have hh := congrArg (Subgroup.map p) he
  rw [Subgroup.map_sup,(map_eq_bot_iff p.ker).mpr le_rfl,sup_bot_eq,Subgroup.map_top,
    MonoidHom.range_eq_top.mpr hp] at hh
  exact hL.1 (hm _ hh)

lemma kernel_nilpotent [Finite G] (p : G →* Q) (hp : Function.Surjective p)
    (hm : ∀ L : Subgroup G, L.map p = ⊤ → L = ⊤) : Group.IsNilpotent p.ker := by
  obtain ⟨n,hn⟩ := (isNilpotent_iff_lowerCentralSeries (frattini G)).mp frattini_nilpotent
  exact (isNilpotent_iff_lowerCentralSeries _).mpr ⟨n,bot_unique
    ((p.ker.lowerCentralSeries_mono n (kernel_le_frattini p hp hm)).trans_eq hn)⟩

variable {N T U : Subgroup G} {p : N →* Q}

/-- The given quotient map takes elements of T onto all of Q. -/
def Covers (p : N →* Q) (T : Subgroup G) : Prop :=
  ∀ q : Q, ∃ x : N, (x:G) ∈ T ∧ p x = q

structure Lift (p : N →* Q) (T : Subgroup G) : Prop where
  le : T ≤ N
  covers : Covers p T
  minimal : ∀ L : Subgroup G, L ≤ T → Covers p L → T ≤ L

theorem minimal_lift [Finite G] (h : U ≤ N) (hs : Covers p U) :
    ∃ T : Subgroup G, T ≤ U ∧ Lift p T := by
  let s := {L : Subgroup G | L ≤ U ∧ Covers p L}
  obtain ⟨T,hT⟩ := (Set.toFinite s).exists_minimal ⟨U,le_rfl,hs⟩
  have ht : T ≤ U ∧ Covers p T := hT.1
  exact ⟨T,ht.1,ht.1.trans h,ht.2,fun L hL h' => hT.2 ⟨hL.trans ht.1,h'⟩ hL⟩

namespace Lift

def projection (h : Lift p T) : T →* Q := p.comp (inclusion h.le)

lemma projection_apply (h : Lift p T) (x : T) :
    h.projection x = p ⟨x,h.le x.property⟩ := rfl

lemma onto (h : Lift p T) : Function.Surjective h.projection := by
  intro q
  obtain ⟨x,hx,he⟩ := h.covers q
  exact ⟨⟨x,hx⟩,he⟩

lemma minimal_image (h : Lift p T) (L : Subgroup T) (hL : L.map h.projection = ⊤) :
    L = ⊤ := by
  apply Subgroup.map_injective T.subtype_injective
  rw [Subgroup.map_top,range_subtype]
  apply le_antisymm (map_subtype_le L) (h.minimal _ (map_subtype_le L) ?_)
  intro q
  obtain ⟨x,hx,he⟩ := show q ∈ L.map h.projection from hL.symm ▸ mem_top q
  exact ⟨⟨x,h.le x.property⟩,⟨x,hx,rfl⟩,he⟩

theorem nilpotent_ker [Finite G] (h : Lift p T) : Group.IsNilpotent h.projection.ker :=
  kernel_nilpotent h.projection h.onto h.minimal_image

end Lift
end LogRank.Chief
