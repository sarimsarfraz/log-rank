module

public import LogRank.Imprimitive.PermStep
public import LogRank.Imprimitive.PermIntransitive

/-!
# Permutation estimates deduced from their primitive cases
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open MulAction Subgroup Imprimitive
open scoped Classical Pointwise

/-- Primitive-case estimates imply both permutation estimates at the same cost. -/
theorem induce (r : ℕ) (C : ℝ) (hq : PrimitiveBound r C) (hp : PrimitiveProfile r C) :
    QuotientBound r C ∧ ProfileBound r C := by
  suffices h : ∀ n ≤ r, QuotientBound n C ∧ ProfileBound n C from h r le_rfl
  intro n hn
  induction n with
  | zero =>
    constructor <;> intro D α _ _ _ _ _ _ hd <;>
      exact False.elim ((Nat.not_lt_zero _) (Fintype.card_pos.trans_le hd))
  | succ n ih =>
    obtain ⟨hq',hp'⟩ := ih (Nat.le_of_succ_le hn)
    constructor
    · intro D α _ _ _ _ _ _ hd T _ _
      have : IsPretransitive D α := ⟨fun x y => by
        obtain ⟨t,ht⟩ := exists_smul_eq T x y
        exact ⟨t,ht⟩⟩
      by_cases h : IsPreprimitive D α
      · exact hq D α (hd.trans hn) T
      obtain ⟨B,hb,hh⟩ := nontrivial_block h
      exact imprimitive_quotient hb hh hq' hd T
    intro D α _ _ _ _ _ _ hd
    by_cases hT : IsPretransitive D α
    · by_cases h : IsPreprimitive D α
      · exact hp D α (hd.trans hn)
      obtain ⟨B,hb,hh⟩ := nontrivial_block h
      exact imprimitive_profile hb hh hp' hd
    exact intransitive_profile hT hp' hd

end LogRank.PermNormalizer
