module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.QuotientGroup.Simple
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A hereditary size parameter for finite groups

A section is a quotient of a subgroup. Bound the logarithmic order
of each nonabelian simple section. This is inherited by all subgroups
and images. It is vacuous for solvable groups.
-/

@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

/-- Every nonabelian simple section of G has log order at most B. -/
def Small (G : Type) [Group G] (B : ℝ) : Prop :=
  ∀ U : Subgroup G, ∀ (S : Type) [Group S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → ∀ p : U →* S, Function.Surjective p → log (Nat.card S:ℝ) ≤ B

namespace Small

lemma mono {D : ℝ} (h : Small G B) (hb : B ≤ D) : Small G D :=
  fun U S _ _ hn p hp => (h U S hn p hp).trans hb

lemma of_injective (h : Small G B) (f : H →* G) (hf : Function.Injective f) :
    Small H B := by
  intro U S _ _ hn p hp
  let e := U.equivMapOfInjective f hf
  exact h (U.map f) S hn (p.comp e.symm.toMonoidHom) (hp.comp e.symm.surjective)

lemma subgroup (h : Small G B) (U : Subgroup G) : Small U B :=
  h.of_injective U.subtype U.subtype_injective

lemma of_surjective (h : Small G B) (f : G →* H) (hf : Function.Surjective f) :
    Small H B := by
  intro U S _ _ hn p hp
  exact h (U.comap f) S hn (p.comp (f.subgroupComap U))
    (hp.comp (f.subgroupComap_surjective U hf))

lemma quotient (h : Small G B) (N : Subgroup G) [N.Normal] : Small (G ⧸ N) B :=
  h.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

lemma solvable [Group.IsSolvable G] : Small G B := by
  intro U S _ _ hn p hp
  exact False.elim (hn ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr
    (Group.isSolvable_of_surjective hp)⟩⟩)

lemma of_order [Finite G] (hb : log (Nat.card G:ℝ) ≤ B) : Small G B := by
  intro U S _ _ hn p hp
  let : Finite S := Finite.of_surjective p hp
  have hc := (Nat.card_le_card_of_surjective p hp).trans (Nat.card_le_card_of_injective
    U.subtype U.subtype_injective)
  exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hc)).trans hb

end Small

end LogRank.Sections
