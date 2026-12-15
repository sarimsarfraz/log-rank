module

public import LogRank.Imprimitive.PermLocal

/-!
# Induction over a system of permutation blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open MulAction Subgroup Imprimitive
open scoped Classical Pointwise

variable {D α : Type} [Group D] [MulAction D α]

variable [Fintype α] [FaithfulSMul D α] [IsPretransitive D α] {C : ℝ} {n : ℕ}

/-- Induction on the numbers of blocks and points per block. -/
theorem imprimitive_profile {B : Set α} (hb : IsBlock D B) (h : ¬ IsTrivialBlock B)
    (hp : ProfileBound n C) (hn : Fintype.card α ≤ n+1) : Chief.Profile D C := by
  have : Nonempty ↥(orbit D B) := ⟨⟨B,mem_orbit_self B⟩⟩
  apply (family (D := D) B (block_points h).nonempty).profile hp
    (Nat.le_of_lt_succ ((smaller_orbit hb h).trans_le hn))
  intro i
  have hi := proper_translate h i
  have hl := card_proper (B := i.val) (fun he => hi (Or.inr he))
  have : Nonempty ↥i.val := (block_points hi).nonempty.to_subtype
  exact hp (within D i.val).range ↥i.val (by omega)

/-- The given normal subgroup is transitive on the blocks. Its local
image at any block is transitive within that block. -/
theorem imprimitive_quotient {B : Set α} (hb : IsBlock D B) (h : ¬ IsTrivialBlock B)
    (hq : QuotientBound n C) (hn : Fintype.card α ≤ n+1)
    (T : Subgroup D) [ht : T.Normal] [IsPretransitive T α] : Sections.Small (D ⧸ T) C := by
  have : Nonempty ↥(orbit D B) := ⟨⟨B,mem_orbit_self B⟩⟩
  apply (family (D := D) B (block_points h).nonempty).quotient hq
    (Nat.le_of_lt_succ ((smaller_orbit hb h).trans_le hn)) T (transitive_translate hb (block_points h).nonempty T)
  intro i
  have hi := proper_translate h i
  have hl := card_proper (B := i.val) (fun he => hi (Or.inr he))
  have : Nonempty ↥i.val := (block_points hi).nonempty.to_subtype
  let K := (T.subgroupOf (stabilizer D i.val)).map (induced D i.val)
  have : K.Normal := (ht.subgroupOf _).map _ (within D i.val).rangeRestrict_surjective
  have : IsPretransitive K ↥i.val := local_transitive (translated_block hb i) T
  exact hq (within D i.val).range ↥i.val (by omega) K

end LogRank.PermNormalizer
