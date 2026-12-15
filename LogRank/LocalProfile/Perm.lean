module

public import LogRank.LocalProfile.Blocks
public import LogRank.LocalProfile.PrimitivePerm
public import LogRank.Imprimitive.PermLocal

/-!
# Permutation groups under the local degree condition
-/

@[expose] public section
noncomputable section
namespace LogRank.LocalProfile
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction
open scoped Classical Matrix commutatorElement Pointwise

open Imprimitive PermNormalizer

variable {D α : Type} [Group D] [Finite D] [Fintype α] [MulAction D α] [FaithfulSMul D α]
  {r n : ℕ} {B : ℝ}

/-- At degree n the original degree parameter r stays fixed. -/
def Perm (n r : ℕ) (B : ℝ) : Prop :=
  ∀ (D α : Type) [Group D] [Finite D] [Fintype α] [Nonempty α]
    [MulAction D α] [FaithfulSMul D α], Condition D r B → Fintype.card α ≤ n →
    Profile D (primitiveBudget r B)

omit [Finite D] in
lemma several (h : ¬ IsPretransitive D α) (hD : Condition D r B)
    (ih : Perm n r B) (hn : Fintype.card α ≤ n+1) :
    Profile D (primitiveBudget r B) := by
  let f (x : α) := toPermHom D ↥(MulAction.orbit D x)
  apply Profile.subdirect (fun x => (f x).rangeRestrict)
    (fun x => (f x).rangeRestrict_surjective)
  · intro g hg
    apply eq_of_smul_eq_smul (α := α)
    intro x
    have he : f x g = 1 := congrArg (fun y : (f x).range => y.val) (hg x)
    let u : ↥(MulAction.orbit D x) := ⟨x,mem_orbit_self x⟩
    have he' : g • x = x :=
      congrArg (fun y : ↥(MulAction.orbit D x) => y.val) (DFunLike.congr_fun he u)
    exact he'.trans (one_smul D x).symm
  intro x
  have hl := card_proper (B := MulAction.orbit D x) (fun he => h
    ((isPretransitive_iff_orbit_eq_univ x).mpr he))
  have : Nonempty ↥(MulAction.orbit D x) := ⟨⟨x,mem_orbit_self x⟩⟩
  exact ih (f x).range ↥(MulAction.orbit D x)
    (hD.of_surjective _ (f x).rangeRestrict_surjective) (by omega)

omit [Finite D] in
lemma imprimitive [IsPretransitive D α] {b : Set α} (hb : IsBlock D b)
    (h : ¬ IsTrivialBlock b) (hD : Condition D r B)
    (ih : Perm n r B) (hn : Fintype.card α ≤ n+1) :
    Profile D (primitiveBudget r B) := by
  have : Nonempty ↥(MulAction.orbit D b) := ⟨⟨b,mem_orbit_self b⟩⟩
  let A := family (D := D) b (block_points h).nonempty
  apply combine A (ih A.act.range ↥(MulAction.orbit D b) (top_condition A hD)
    (Nat.le_of_lt_succ ((smaller_orbit hb h).trans_le hn)))
  intro i
  have hi := proper_translate h i
  have hl := card_proper (B := i.val) (fun he => hi (Or.inr he))
  have : Nonempty ↥i.val := (block_points hi).nonempty.to_subtype
  let f : A.π.ker →* (within D i.val).range := A.ρ i
  exact ih f.range ↥i.val (local_condition A hD i) (by omega)

theorem perm (hb : 1 ≤ B) : Perm r r B := by
  suffices hh : ∀ n ≤ r, Perm n r B from hh r le_rfl
  intro n hn
  induction n with
  | zero =>
    intro D α _ _ _ _ _ _ _ hd
    exact False.elim ((Nat.not_lt_zero _) (Fintype.card_pos.trans_le hd))
  | succ n ih =>
    intro D α _ _ _ _ _ _ hD hd
    have hs := ih (Nat.le_of_succ_le hn)
    by_cases ht : IsPretransitive D α
    · by_cases hp : IsPreprimitive D α
      · exact primitive_perm hD hb (hd.trans hn)
      obtain ⟨b,hb',hh⟩ := nontrivial_block hp
      exact imprimitive hb' hh hD hs hd
    exact several ht hD hs hd

end LogRank.LocalProfile
