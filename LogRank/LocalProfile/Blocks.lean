module

public import LogRank.LocalProfile.Basic
public import LogRank.Imprimitive.Blocks

/-!
# Passing the degree condition to the images of the common block kernel
-/

@[expose] public section
noncomputable section
namespace LogRank.LocalProfile
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction
open scoped Classical Matrix commutatorElement Pointwise

open Imprimitive

variable {D I : Type} [Group D] (A : Blocks D I) {r : ℕ} {B C : ℝ}

lemma top_condition (h : Condition D r B) : Condition A.act.range r B :=
  h.of_surjective A.π A.act.rangeRestrict_surjective

/-- The image of the common kernel
needs a degree condition. Normality gives the required inheritance. -/
lemma local_condition (h : Condition D r B) (i : I) : Condition (A.ρ i).range r B :=
  (h.subnormal A.π.normal_ker.isSubnormal).of_surjective _ (A.ρ i).rangeRestrict_surjective

lemma combine [Finite I] (ht : Profile A.act.range C)
    (hl : ∀ i, Profile (A.ρ i).range C) : Profile D C := by
  refine Profile.extension A.π A.act.rangeRestrict_surjective ?_ ht
  apply Profile.subdirect (fun i => (A.ρ i).rangeRestrict)
    (fun i => (A.ρ i).rangeRestrict_surjective) _ hl
  intro x hx
  exact A.detect x fun i => congrArg (fun y : (A.ρ i).range => y.val) (hx i)

end LogRank.LocalProfile
