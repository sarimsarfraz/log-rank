module
public import LogRank.LinearNormalizer.Profile
public import LogRank.LinearNormalizer.Target

/-! Primitive linear normalizer and composition-factor bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {r : ℕ} {B : ℝ}


open Sections Chief

/-- If T acts irreducibly, the quotient over T has only small
nonabelian simple sections. No bound on scalar orders is assumed. -/
theorem primitive_bound (hd : Dichotomy r B) (hb : 1 ≤ B) :
    PrimitiveBound r (primitiveBudget r B) := by
  intro D δ _ _ _ _ _ U hu hr hp T _ ht
  obtain ⟨C,s,hc,hcent⟩ := self_centralizing D
  exact quotient_bound hc (components_included hu hc ht) (core_bound hd hb hu hr hp hc hcent)

/-- All nonabelian composition factors are small or alternating. -/
theorem primitive_profile (hd : Dichotomy r B) (hb : 1 ≤ B) :
    PrimitiveProfile r (primitiveBudget r B) := by
  intro D δ _ _ _ _ _ U hu hr hp
  obtain ⟨C,s,hc,hcent⟩ := self_centralizing D
  let _ := hc.product_normal
  refine Profile.normal _ ((core_profile hd hu hr hp hc).mono (budget_ge hb r))
    (Profile.of_small (Small.of_order ?_))
  rw [← index_eq_card]
  exact core_bound hd hb hu hr hp hc hcent

end LogRank.LinearNormalizer
