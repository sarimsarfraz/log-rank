module

public import LogRank.LocalProfile.Perm
public import LogRank.LocalProfile.PrimitiveLinear
public import LogRank.Imprimitive.Isotypic

/-!
# Composition factors of one finite linear group

Both block inductions pass the degree condition only to images of
normal subgroups. The condition can depend on the original degree bound.
-/

@[expose] public section
noncomputable section
namespace LogRank.LocalProfile
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction
open scoped Classical Matrix commutatorElement Pointwise

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ]
  {U : URep D δ} {r : ℕ} {B C : ℝ}

open Imprimitive Charts

def Linear (n r : ℕ) (B : ℝ) : Prop :=
  ∀ (D δ : Type) [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    (U : URep D δ), Condition D r B → Function.Injective U.mat → Fintype.card δ ≤ n →
    Profile D (primitiveBudget r B)

variable {n : ℕ} {A : Type} [Fintype A] {H : Subgroup D} [H.Normal]

theorem through_blocks (P : Table H A) (hD : Condition D r B) (hb : 1 ≤ B)
    (hu : Function.Injective U.mat) (hc : 1 < (types P U).card)
    (hd : Fintype.card δ ≤ n+1) (hn : n+1 ≤ r) (ih : Linear n r B) :
    Profile D (primitiveBudget r B) := by
  have : Nonempty ↥(types P U) := (card_pos.mp (Nat.zero_lt_of_lt hc)).to_subtype
  let F := constituentBlocks P U hu
  apply combine F (perm hb F.act.range ↥(types P U) (top_condition F hD)
    ((card_labels P U).trans (hd.trans hn)))
  intro i
  obtain ⟨hl,hh⟩ := degree_local P U hc hd i
  have : NeZero ((isotypic P U).dim i.val) := ⟨hl.ne'⟩
  let V := (isotypic P U).block i.val
  let f : F.π.ker →* Image V := F.ρ i
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have : Fintype f.range := Fintype.ofFinite _
  exact ih f.range _ ((faithful V).restrict f.range) (local_condition F hD i)
    ((injective V).comp f.range.subtype_injective) hh

theorem linear (hb : 1 ≤ B) : Linear r r B := by
  suffices hh : ∀ n ≤ r, Linear n r B from hh r le_rfl
  intro m hm
  induction m with
  | zero =>
    intro D δ _ _ _ _ _ U _ _ hd
    exact False.elim ((Nat.not_lt_zero _) (Fintype.card_pos.trans_le hd))
  | succ m ih =>
    intro D δ _ _ _ _ _ U hD hu hd
    by_cases h : Primitive U
    · exact primitive_linear hD hb hu (hd.trans hm) h
    unfold Primitive at h
    push Not at h
    obtain ⟨H,hH,A,hA,P,hc⟩ := h
    exact through_blocks P hD hb hu hc hd hm (ih (Nat.le_of_succ_le hm))

theorem profile [Nonempty δ] (h : Condition D r B) (hb : 1 ≤ B)
    (hu : Function.Injective U.mat) (hr : Fintype.card δ ≤ r) :
    Profile D (primitiveBudget r B) :=
  linear hb D δ U h hu hr

end LogRank.LocalProfile
