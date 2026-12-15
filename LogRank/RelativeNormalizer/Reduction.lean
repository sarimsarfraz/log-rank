module

public import LogRank.RelativeNormalizer.Perm
public import LogRank.Imprimitive.Isotypic

/-!
# Linear reduction with profile on the irreducible normal subgroup
-/

@[expose] public section
noncomputable section
namespace LogRank.RelativeNormalizer
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction Imprimitive
open scoped Classical Matrix commutatorElement

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ]
  {U : URep D δ} {r : ℕ} {B C : ℝ}

open Charts

variable {A : Type} [Fintype A] {H : Subgroup D} [H.Normal]

lemma linear_step {n : ℕ} (hs : Stable r B) (hn : n+1 ≤ r)
    (hq : PermBound r B C) (h : Bound n B C)
    (P : Table H A) (hu : Function.Injective U.mat) (hc : 1 < (types P U).card)
    (hd : Fintype.card δ ≤ n+1) (T : Subgroup D) [T.Normal]
    (ht : (U.restrict T).Scalar) (hp : Profile T B) : Small (D ⧸ T) C := by
  have : Nonempty ↥(types P U) := (card_pos.mp (Nat.zero_lt_of_lt hc)).to_subtype
  have hi := (card_labels P U).trans (hd.trans hn)
  let F := constituentBlocks P U hu
  apply block_quotient F hq hi T hp (transitive_onTypes P U T ht)
  intro i
  have hp' := local_profile F hs hi T hp i (fun g => by
    change g ∈ inertia (action P) i.val ↔ onTypes P U g i = i
    rw [mem_inertia,action_apply,Subtype.ext_iff,onTypes_apply])
  let V := (isotypic P U).block i.val
  obtain ⟨hl,hh⟩ := degree_local P U hc hd i
  have : NeZero ((isotypic P U).dim i.val) := ⟨hl.ne'⟩
  have : Finite (Image V) := Finite.of_surjective _ (surjective V)
  have : Fintype (Image V) := Fintype.ofFinite _
  have hV := scalar_image V _ (scalar_block (isotypic P U) T ht i.val)
  let K := T.subgroupOf (inertia (action P) i.val)
  have : (K.map (project V)).Normal := (Subgroup.normal_comap _).map _ (surjective V)
  exact h (Image V) _ (faithful V) (injective V) hh (K.map (project V)) hV hp'

theorem reduce (hs : Stable r B) (hl : PrimitiveLinear r B C)
    (hp : PrimitivePerm r B C) : Bound r B C := by
  have hq := perm_reduce hs hp
  suffices h : ∀ n ≤ r, Bound n B C from h r le_rfl
  intro n hn
  induction n with
  | zero =>
    intro D δ _ _ _ _ _ U hu hd
    exact False.elim ((Nat.not_lt_zero _) (Fintype.card_pos.trans_le hd))
  | succ n ih =>
    intro D δ _ _ _ _ _ U hu hd T _ ht hT
    by_cases h : Primitive U
    · exact hl hu (hd.trans hn) h T ht hT
    unfold Primitive at h
    push Not at h
    obtain ⟨H,hnH,A,hA,P,hc⟩ := h
    exact linear_step hs hn hq (ih (Nat.le_of_succ_le hn)) P hu hc hd T ht hT

end LogRank.RelativeNormalizer
