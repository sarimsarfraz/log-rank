module
public import LogRank.LocalProfile.Spec
public import LogRank.LinearNormalizer.Primitive

/-!
# A primitive profile from the composition factors of the same group

Each perfect component is normal in the full component product. Its
simple quotient therefore occurs in the local hypothesis.
-/

@[expose] public section
noncomputable section
namespace LogRank.LocalProfile
open GroupEntropy LinearNormalizer Subgroup Finset Sections Chief
open scoped Classical Matrix commutatorElement

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ} {r : ℕ} {B : ℝ} {C : Subgroup D} {s : Finset (Subgroup D)}

lemma controlled_linear (h : Condition D r B) (hu : Function.Injective U.mat)
    (hr : Fintype.card δ ≤ r) (hp : Primitive U) (hc : Core C s) : Controlled s B := by
  intro L hl
  have hn : L.IsSubnormal := by
    refine IsSubnormal.step _ _ (le_joined hl) hc.stable.normal.isSubnormal ?_
    apply (normal_subgroupOf_iff_le_normalizer (le_joined hl)).mpr
    refine joined_le fun K hk => ?_
    by_cases he : K = L
    · exact he ▸ le_normalizer
    exact (hc.commute K hk L hl he).trans (centralizer_le_normalizer _)
  let V := adjoint (U.restrict L)
  have hk : center L ≤ V.mat.ker := by
    intro x hx
    exact (adjoint_ker _ x).mpr (center_scalar hp hc hl x hx)
  have hk' : V.mat.ker ≤ center L := by
    intro x hx
    exact scalar_center (U := U.restrict L)
      (fun _ _ he => Subtype.ext (hu he)) x ((adjoint_ker _ x).mp hx)
  let _ := (hc.components L hl).simple
  refine h L hn _ (hc.components L hl).factor_nonabelian
    (QuotientGroup.mk' (center L)) (QuotientGroup.mk'_surjective _) _
    (descend V _ hk) (descend_injective _ _ hk hk') ?_
  rw [Fintype.card_prod,sq]
  exact Nat.mul_le_mul hr hr

theorem primitive_linear (h : Condition D r B) (hb : 1 ≤ B) (hu : Function.Injective U.mat)
    (hr : Fintype.card δ ≤ r) (hp : Primitive U) :
    Profile D (primitiveBudget r B) := by
  obtain ⟨C,s,hc,hcent⟩ := self_centralizing D
  let _ := hc.product_normal
  let _ := classTwo_solvable hc.classTwo
  have hd := controlled_linear h hu hr hp hc
  have he : Profile (C ⊔ Joined s : Subgroup D) B := by
    refine profile_sup (le_centralizer_iff.mp hc.central) (Profile.of_small Small.solvable)
      (profile_join hc.commute fun L hl => ?_)
    let _ := (hc.components L hl).simple
    exact Profile.normal (center L) (Profile.of_small Small.solvable)
      (LinearNormalizer.simple_profile (hd L hl))
  refine Profile.normal _ (he.mono (LinearNormalizer.budget_ge hb r))
    (Profile.of_small (Small.of_order ?_))
  rw [← index_eq_card]
  exact core_bound_of_control hd hb hu hr hp hc hcent

end LogRank.LocalProfile
