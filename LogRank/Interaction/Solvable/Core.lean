module
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Order.Preorder.Finite
public import LogRank.CentralSpec

/-!
# A self-centralizing normal subgroup of class at most two

Maximize a normal class-two subgroup C directly in the solvable group.
If its centralizer is larger, choose a minimal normal subgroup H of the
ambient group inside the centralizer that is not contained in C.
Solvability makes the derived subgroup of H proper, so it is contained
in C. Then the product of C and H still has class at most two.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open Subgroup
open scoped Classical commutatorElement

variable {G : Type} [Group G]

lemma class_two_of_comm {C : Subgroup G} (hc : ⁅C,C⁆ ≤ centralizer C) : ClassTwo C := by
  intro x y
  refine mem_center_iff.mpr fun z => Subtype.ext ?_
  exact mem_centralizer_iff.mp (hc (commutator_mem_commutator x.2 y.2)) z z.2

lemma enlarge {C H : Subgroup G} [C.Normal] [H.Normal] (hc : ⁅C,C⁆ ≤ centralizer C)
    (hh : H ≤ centralizer C) (hd : ⁅H,H⁆ ≤ C) :
    ⁅C ⊔ H, C ⊔ H⁆ ≤ centralizer (C ⊔ H : Subgroup G) := by
  have h₁ : ⁅C,H⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp hh)
  have h₂ : ⁅H,C⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr hh
  have h₃ : ⁅C ⊔ H,C ⊔ H⁆ ≤ C ⊓ centralizer C := by
    rw [commutator_sup_right, commutator_sup_left, commutator_sup_left, h₁, h₂, sup_bot_eq,
      bot_sup_eq]
    exact sup_le (le_inf (commutator_le_left _ _) hc)
      (le_inf hd ((commutator_le_left _ _).trans hh))
  refine h₃.trans (le_centralizer_iff.mpr (sup_le ?_ ?_))
  · exact le_centralizer_iff.mp inf_le_right
  exact hh.trans (centralizer_le (show (↑(C ⊓ centralizer C : Subgroup G) : Set G) ⊆ C from
    inf_le_left))

variable (G) [Finite G] [Group.IsSolvable G]

theorem exists_core :
    ∃ C : Subgroup G, C.Normal ∧ ClassTwo C ∧ centralizer C ≤ C := by
  let S : Set (Subgroup G) := {C | C.Normal ∧ ⁅C,C⁆ ≤ centralizer C}
  have hn : S.Nonempty := ⟨⊥, inferInstance, by simp⟩
  obtain ⟨C, ⟨hc, h₂⟩, hmax⟩ := S.toFinite.exists_maximal hn
  let : C.Normal := hc
  refine ⟨C, hc, class_two_of_comm h₂, ?_⟩
  by_contra he
  let T : Set (Subgroup G) := {H | H.Normal ∧ H ≤ centralizer C ∧ ¬ H ≤ C}
  have ht : T.Nonempty := ⟨centralizer C, inferInstance, le_rfl, he⟩
  obtain ⟨H, ⟨hh, hl, hu⟩, hmin⟩ := T.toFinite.exists_minimal ht
  let : H.Normal := hh
  have hn' : H ≠ ⊥ := fun eq => hu (eq ▸ bot_le)
  have hd : ⁅H,H⁆ < H := Group.IsSolvable.commutator_lt_of_ne_bot hn'
  have hd' : ⁅H,H⁆ ≤ C := by
    by_contra hh'
    exact hd.not_ge (hmin (show ⁅H,H⁆ ∈ T from ⟨inferInstance, hd.le.trans hl, hh'⟩) hd.le)
  have hs : C ⊔ H ∈ S := ⟨inferInstance, enlarge h₂ hl hd'⟩
  exact hu (le_sup_right.trans (hmax hs le_sup_left))

end LogRank.Interaction.Solvable
