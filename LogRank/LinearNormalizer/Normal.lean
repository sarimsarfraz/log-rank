module
public import LogRank.LinearNormalizer.Core
public import LogRank.Sections.Extension

/-! Irreducible normal subgroups contain all perfect components. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ} {r : ℕ} {B : ℝ}


open Sections

variable {L C T : Subgroup D} {s : Finset (Subgroup D)}

omit [Fintype D] in
lemma moving_component [T.Normal] (hc : Core C s) (hl : L ∈ s)
    (hn : ¬ L ≤ T) : T ≤ normalizer (L : Set D) := by
  intro t ht
  apply mem_normalizer_iff_map_conj_eq.mpr
  change turn t L = L
  by_contra he
  have hh := commutator_eq_bot_iff_le_centralizer.mpr
    (hc.commute _ (hc.stable L hl t) _ hl he)
  let p := QuotientGroup.mk' T
  have hp : p.comp (MulAut.conj t).toMonoidHom = p := by
    apply MonoidHom.ext
    intro x
    change p (t*x*t⁻¹) = p x
    have hm : p t = 1 := (QuotientGroup.eq_one_iff t).mpr ht
    rw [map_mul,map_mul,map_inv,hm,one_mul,inv_one,mul_one]
  have hm := congrArg (Subgroup.map p) hh
  rw [map_commutator,turn,Subgroup.map_map,hp,← map_commutator,
    (hc.components L hl).perfect,Subgroup.map_bot,Subgroup.map_eq_bot_iff] at hm
  exact hn (by simpa [p] using hm)

omit [Fintype D] in
lemma component_alternative [T.Normal] (hc : Core C s) (hl : L ∈ s) :
    L ≤ T ∨ L ≤ centralizer T := by
  by_cases h : L ≤ T
  · exact Or.inl h
  have hn : L ≤ normalizer (L ⊓ T : Subgroup D) := by
    rw [le_normalizer_iff_commutator_le_right]
    exact le_inf ((commutator_mono le_rfl inf_le_left).trans (commutator_le_self _))
      ((commutator_mono le_rfl inf_le_right).trans (commutator_le_right _ _))
  have ht : L ⊓ T < L := lt_of_le_not_ge inf_le_left (fun hh => h (hh.trans inf_le_right))
  have hh := (hc.components L hl).minimal _ hn ht
  exact Or.inr (central_of_perfect (hc.components L hl).perfect
    ((le_inf (le_normalizer_iff_commutator_le_left.mp (moving_component hc hl h))
      (commutator_le_right L T)).trans hh))

omit [Fintype D] [Nonempty δ] in
lemma components_included [T.Normal] (hu : Function.Injective U.mat) (hc : Core C s)
    (ht : (U.restrict T).Scalar) : Joined s ≤ T := by
  refine joined_le fun L hl => (component_alternative (T := T) hc hl).resolve_right ?_
  intro h
  apply (hc.components L hl).nonabelian
  refine le_centralizer_iff_isMulCommutative.mp fun x hx => mem_centralizer_iff.mpr ?_
  have hm : U.mat x ∈ (U.restrict T).inter (U.restrict T) := by
    refine (URep.mem_inter_iff _ _ _).mpr fun t => ?_
    rw [URep.restrict_mat,← map_mul,← map_mul,mem_centralizer_iff.mp (h hx) t t.property]
  exact fun y _ => mem_center_iff.mp (scalar_center hu x (ht _ hm)) y

omit [Fintype D] in
lemma classTwo_solvable (hc : ⁅C,C⁆ ≤ centralizer C) : Group.IsSolvable C := by
  have hsub : ⁅(⊤ : Subgroup C),⊤⁆ ≤ center C := by
    rw [commutator_le]
    exact fun x _ y _ => Interaction.Solvable.class_two_of_comm hc x y
  refine ⟨2,?_⟩
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ,Subgroup.derivedSeries_zero]
  exact eq_bot_iff.mpr ((commutator_mono hsub hsub).trans
    (commutator_self_eq_bot_iff.mpr inferInstance).le)

lemma quotient_bound [T.Normal] (hc : Core C s)
    (ht : Joined s ≤ T) (hb : log ((C ⊔ Joined s).index:ℝ) ≤ B) :
    Small (D ⧸ T) B := by
  let p := QuotientGroup.mk' T
  let N := C.map p
  let _ := hc.normal
  let _ : N.Normal := hc.normal.map p (QuotientGroup.mk'_surjective _)
  let _ := classTwo_solvable hc.classTwo
  let _ : Group.IsSolvable N := Group.isSolvable_of_surjective (p.subgroupMap_surjective C)
  apply Small.normal N Small.solvable
  apply Small.of_order
  rw [← index_eq_card,← index_comap_of_surjective N (QuotientGroup.mk'_surjective T)]
  have hh : C ⊔ Joined s ≤ N.comap p := by
    refine sup_le (le_comap_map _ _) fun x hx => ?_
    change p x ∈ N
    exact (show p x = 1 from (QuotientGroup.eq_one_iff x).mpr (ht hx)).symm ▸ N.one_mem
  exact (log_nat_mono index_pos (index_antitone hh)).trans hb

end LogRank.LinearNormalizer
