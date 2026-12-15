module
public import LogRank.PermNormalizer.Primitive
public import LogRank.Imprimitive.Perm
public import LogRank.Chief.Construction

/-!
# Bound for the quotient by a transitive normal permutation subgroup

Assume the simple-group size dichotomy for faithful representations
of degree at most r squared. We bound every nonabelian simple section
above a transitive normal subgroup. Without that subgroup we get the
same bound with an alternating exception, even for arbitrary sections.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}


/-- The normalizer estimate. -/
theorem quotient (hd : Dichotomy r B) (hb : 1 ≤ B) :
    QuotientBound r (primitiveBudget r B) :=
  (induce _ _ (primitive_quotient hd hb) (primitive_profile hd hb)).1

/-- Classification of the nonabelian composition factors. -/
theorem profile (hd : Dichotomy r B) (hb : 1 ≤ B) :
    ProfileBound r (primitiveBudget r B) :=
  (induce _ _ (primitive_quotient hd hb) (primitive_profile hd hb)).2

variable [Finite D] [Fintype α] [Nonempty α] [MulAction D α] [FaithfulSMul D α]

/-- Applying the profile bound to a restricted action gives the same
classification for arbitrary nonabelian simple sections. -/
theorem sections (hd : Dichotomy r B) (hb : 1 ≤ B) (hn : Fintype.card α ≤ r)
    (U : Subgroup D) (S : Type) [Group S] [IsSimpleGroup S] (hs : ¬ IsMulCommutative S)
    (p : U →* S) (hp : Function.Surjective p) :
    Small S (primitiveBudget r B) ∨
      ∃ k : ℕ, 7 ≤ k ∧ Nonempty (S ≃* alternatingGroup (Fin k)) := by
  exact profile hd hb U α hn ⊤ IsSubnormal.top S hs
    (p.comp (Subgroup.topEquiv (G := U)).toMonoidHom)
    (hp.comp (Subgroup.topEquiv (G := U)).surjective)

/-- The resulting series in the concrete setting of permutation groups. -/
theorem series (hd : Dichotomy r B) (hb : 1 ≤ B) (hn : Fintype.card α ≤ r)
    {q : ℕ} {C : ℝ} (hc : primitiveBudget r B ≤ C) (hq : (q:ℝ)^2 ≤ C) :
    ∃ S : Series D C, (∀ i < S.depth, Interval (S.N i) (S.N (i+1))) ∧
      (∀ i < S.depth, S.large i → LargePower (S.Q i) q) ∧
      (∀ j ≤ S.depth, S.Protected j (primitiveBudget r B)) :=
  series_exists (profile hd hb D α hn) hc hq

end LogRank.PermNormalizer
