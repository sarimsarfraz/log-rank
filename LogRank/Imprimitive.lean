module

public import LogRank.Imprimitive.Isotypic

/-!
# From primitive linear and general permutation groups to all finite linear groups
-/

@[expose] public section
noncomputable section
namespace LogRank.Imprimitive
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open scoped Classical Matrix commutatorElement

variable {r : ℕ} {B : ℝ}

theorem profile (hl : PrimitiveProfile r B) (hp : PermNormalizer.ProfileBound r B) :
    ProfileBound r B := by
  suffices h : ∀ n ≤ r, ProfileBound n B from h r le_rfl
  intro n hn
  induction n with
  | zero =>
    intro D δ _ _ _ _ _ U hu hd
    exact False.elim ((Nat.not_lt_zero _) (Fintype.card_pos.trans_le hd))
  | succ n ih =>
    intro D δ _ _ _ _ _ U hu hd
    by_cases h : Primitive U
    · exact hl hu (hd.trans hn) h
    unfold Primitive at h
    push Not at h
    obtain ⟨H,hnH,A,hA,P,hc⟩ := h
    have : Nonempty ↥(types P U) := (card_pos.mp (Nat.zero_lt_of_lt hc)).to_subtype
    exact (constituentBlocks P U hu).profile hp ((card_labels P U).trans (hd.trans hn))
      (profile_local P U (ih (Nat.le_of_succ_le hn)) hu hc hd)

theorem quotient (hl : PrimitiveBound r B) (hp : PermNormalizer.QuotientBound r B) :
    AltSlots.NormalizerBound r B := by
  suffices h : ∀ n ≤ r, AltSlots.NormalizerBound n B from h r le_rfl
  intro n hn
  induction n with
  | zero =>
    intro D δ _ _ _ _ _ U hu hd
    exact False.elim ((Nat.not_lt_zero _) (Fintype.card_pos.trans_le hd))
  | succ n ih =>
    intro D δ _ _ _ _ _ U hu hd T _ ht
    by_cases h : Primitive U
    · exact hl hu (hd.trans hn) h T ht
    unfold Primitive at h
    push Not at h
    obtain ⟨H,hnH,A,hA,P,hc⟩ := h
    have : Nonempty ↥(types P U) := (card_pos.mp (Nat.zero_lt_of_lt hc)).to_subtype
    exact (constituentBlocks P U hu).quotient hp ((card_labels P U).trans (hd.trans hn))
      T (transitive_onTypes P U T ht)
      (quotient_local P U (ih (Nat.le_of_succ_le hn)) hu hc hd T ht)

end LogRank.Imprimitive
