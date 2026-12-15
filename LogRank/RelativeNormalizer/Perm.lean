module

public import LogRank.RelativeNormalizer.Blocks
public import LogRank.Imprimitive.PermStep

/-!
# Permutation reduction with profile on the transitive group
-/

@[expose] public section
noncomputable section
namespace LogRank.RelativeNormalizer
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction Imprimitive
open scoped Classical Matrix commutatorElement

open PermNormalizer
open scoped Pointwise

variable {r n : ℕ} {B C : ℝ}

theorem perm_step (hs : Stable r B) (hn : n+1 ≤ r) (h : PermBound n B C)
    {D α : Type} [Group D] [Finite D] [Fintype α] [MulAction D α] [FaithfulSMul D α]
    [IsPretransitive D α] {b : Set α} (hb : IsBlock D b) (hnon : ¬ IsTrivialBlock b)
    (hd : Fintype.card α ≤ n+1) (T : Subgroup D) [ht : T.Normal] [IsPretransitive T α]
    (hp : Profile T B) : Small (D ⧸ T) C := by
  have : Nonempty ↥(MulAction.orbit D b) := ⟨⟨b,mem_orbit_self b⟩⟩
  have hi := Nat.le_of_lt_succ ((smaller_orbit hb hnon).trans_le hd)
  let A := family (D := D) b (block_points hnon).nonempty
  apply block_quotient A h hi T hp (transitive_translate hb (block_points hnon).nonempty T)
  intro i
  have hp' := local_profile A hs (hi.trans (Nat.le_of_succ_le hn)) T hp i (fun g => by
    change g ∈ stabilizer D i.val ↔ (g • i : ↥(MulAction.orbit D b)) = i
    rw [mem_stabilizer_iff,Subtype.ext_iff]
    rfl)
  have hi' := proper_translate hnon i
  have hl := card_proper (B := i.val) (fun he => hi' (Or.inr he))
  have : Nonempty ↥i.val := (block_points hi').nonempty.to_subtype
  let K := (T.subgroupOf (stabilizer D i.val)).map (induced D i.val)
  have : K.Normal := (ht.subgroupOf _).map _ (within D i.val).rangeRestrict_surjective
  have : IsPretransitive K ↥i.val := local_transitive (translated_block hb i) T
  exact h (within D i.val).range ↥i.val (by omega) K hp'

theorem perm_reduce (hs : Stable r B) (h : PrimitivePerm r B C) :
    PermBound r B C := by
  suffices hh : ∀ n ≤ r, PermBound n B C from hh r le_rfl
  intro n hn
  induction n with
  | zero =>
    intro D α _ _ _ _ _ _ hd
    exact False.elim ((Nat.not_lt_zero _) (Fintype.card_pos.trans_le hd))
  | succ n ih =>
    intro D α _ _ _ _ _ _ hd T _ _ hp
    have : IsPretransitive D α := ⟨fun x y => by
      obtain ⟨t,ht⟩ := exists_smul_eq T x y
      exact ⟨t,ht⟩⟩
    by_cases hpr : IsPreprimitive D α
    · exact h D α (hd.trans hn) T hp
    obtain ⟨b,hb,hh⟩ := nontrivial_block hpr
    exact perm_step hs hn (ih (Nat.le_of_succ_le hn)) hb hh hd T hp

end LogRank.RelativeNormalizer
