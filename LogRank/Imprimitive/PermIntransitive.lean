module

public import LogRank.Imprimitive.PermGeometry
public import LogRank.Imprimitive.Blocks

/-!
# Permutation groups with several orbits
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open MulAction Subgroup Imprimitive
open scoped Classical Pointwise

variable {D α : Type} [Group D] [MulAction D α]

variable [Fintype α] [FaithfulSMul D α] {C : ℝ} {n : ℕ}

/-- Combine the faithful images on all orbits. Allow repeated orbits so
the original set of points can serve as the indexing set. -/
theorem intransitive_profile (h : ¬ IsPretransitive D α)
    (hp : ProfileBound n C) (hn : Fintype.card α ≤ n+1) : Chief.Profile D C := by
  let f (x : α) := toPermHom D ↥(orbit D x)
  apply Chief.Profile.subdirect (fun x => (f x).rangeRestrict)
    (fun x => (f x).rangeRestrict_surjective)
  · intro g hg
    apply eq_of_smul_eq_smul (α := α)
    intro x
    have he : f x g = 1 := congrArg (fun y : (f x).range => y.val) (hg x)
    let u : ↥(orbit D x) := ⟨x,mem_orbit_self x⟩
    have he' : g • x = x :=
      congrArg (fun y : ↥(orbit D x) => y.val) (DFunLike.congr_fun he u)
    exact he'.trans (one_smul D x).symm
  intro x
  have hl := card_proper (B := orbit D x) (fun he => h
    ((isPretransitive_iff_orbit_eq_univ x).mpr he))
  have : Nonempty ↥(orbit D x) := ⟨⟨x,mem_orbit_self x⟩⟩
  exact hp (f x).range ↥(orbit D x) (by omega)

end LogRank.PermNormalizer
