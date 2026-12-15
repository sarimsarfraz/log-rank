module
public import LogRank.RelativeNormalizer.LowAlternating
public import LogRank.RelativeNormalizer.Spec

/-!
# Restricting a composition profile to a subgroup of bounded index

Intersecting a subgroup with a normal subgroup and projecting it to
the quotient both decrease index. Applying the same threshold at each
step of a composition series avoids any accumulation over its length.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Real Subgroup Sections
open scoped Classical

variable {G S : Type} [Group G] [Group S] {r : ℕ} {B C : ℝ}

lemma simple_projection [Finite G] [Nontrivial G] :
    ∃ (S : Type) (_ : Group S) (_ : IsSimpleGroup S) (f : G →* S),
      Function.Surjective f := by
  let s : Set (Subgroup G) := {K | K.Normal ∧ K ≠ ⊤}
  obtain ⟨K,⟨hn,hne⟩,hmax⟩ := (Set.toFinite s).exists_maximal
    ⟨⊥,normal_bot,bot_ne_top⟩
  have h : Interval K ⊤ := by
    refine ⟨hn,normal_top,lt_top_iff_ne_top.mpr hne,fun L hl hkl _ => ?_⟩
    by_cases he : L = ⊤
    · exact Or.inr he
    exact Or.inl (le_antisymm (hmax ⟨hl,he⟩ hkl) hkl)
  obtain ⟨L,hL,_,hS⟩ := h.simple_quotient
  let e := (Subgroup.topEquiv (G := G)).symm
  exact ⟨_,_,hS,(QuotientGroup.mk' L).comp e.toMonoidHom,
    (QuotientGroup.mk'_surjective L).comp e.surjective⟩

namespace Profile

lemma of_equiv (h : Profile G B) (e : G ≃* S) : Profile S B :=
  h.of_surjective e.toMonoidHom e.surjective

lemma ker_local (f : G →* S) (U : Subgroup G) (h : Profile (U.subgroupOf f.ker) B) :
    Profile (f.subgroupMap U).ker B := by
  let V := U.subgroupOf f.ker
  let j : V →* U := (f.ker.subtype.comp V.subtype).codRestrict U (fun x => x.property)
  have hj : ∀ x, j x ∈ (f.subgroupMap U).ker :=
    fun x => MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp x.val.property))
  refine h.of_surjective (j.codRestrict _ hj) ?_
  intro x
  have hx : (x.val.val:G) ∈ f.ker := MonoidHom.mem_ker.mpr
    (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
  exact ⟨⟨⟨x.val.val,hx⟩,x.val.property⟩,rfl⟩

lemma simple_low [IsSimpleGroup S] (h : Profile S B) (U : Subgroup S) (hi : U.index ≤ r)
    (hb : B ≤ C) (hc : 10^4 * (1 + log (r:ℝ))^2 ≤ C) : Profile U C := by
  by_cases ha : IsMulCommutative S
  · exact of_small (Small.solvable.subgroup U)
  rcases h ⊤ IsSubnormal.top S ha (Subgroup.topEquiv (G := S)).toMonoidHom
      (Subgroup.topEquiv (G := S)).surjective with hs|⟨k,_,⟨e⟩⟩
  · exact of_small ((hs.mono hb).subgroup U)
  have hU : (U.map e.toMonoidHom).index ≤ r := (U.index_map_equiv e).trans_le hi
  exact (RelativeNormalizer.alternating_low _ hU hc).of_equiv
    (U.equivMapOfInjective e.toMonoidHom e.injective).symm

theorem low_index_of {G : Type} [Group G] [Finite G] (h : Profile G B) (U : Subgroup G)
    (hi : U.index ≤ r) (hb : B ≤ C) (hc : 10^4 * (1 + log (r:ℝ))^2 ≤ C) :
    Profile U C := by
  rcases subsingleton_or_nontrivial G with hG|hG
  · exact of_small Small.solvable
  obtain ⟨S,gs,hs,f,hf⟩ := simple_projection (G := G)
  have hm := Nat.le_of_dvd (index_pos (H := U)) (U.index_map_dvd hf)
  have hk : (U.subgroupOf f.ker).index ≤ r :=
    (AltIndex.index_preimage U f.ker.subtype).trans hi
  have hn : Nat.card f.ker < Nat.card G := by
    rw [← f.ker.card_mul_index]
    exact lt_mul_of_one_lt_right Nat.card_pos (one_lt_index_of_ne_top (Subdirect.ker_ne_top hf))
  apply extension _ (f.subgroupMap_surjective U)
  · exact ker_local f U (low_index_of (G := f.ker) (h.subnormal f.normal_ker.isSubnormal) _ hk hb hc)
  exact (h.of_surjective f hf).simple_low _ (hm.trans hi) hb hc
termination_by Nat.card G

theorem low_index_sharp [Finite G] (h : Profile G B) (U : Subgroup G) (hi : U.index ≤ r) :
    Profile U (max B (10^4 * (1 + log (r:ℝ))^2)) :=
  h.low_index_of U hi (le_max_left _ _) (le_max_right _ _)

theorem low_index [Finite G] (h : Profile G B) (U : Subgroup G) (hi : U.index ≤ r) :
    Profile U (max B (10^10 * (1 + log (r:ℝ))^4)) := by
  refine h.low_index_of U hi (le_max_left _ _) ((le_trans ?_ (le_max_right _ _)))
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀
    (by linarith [log_natCast_nonneg r]) (by decide)) (sq_nonneg _) (by norm_num)

end Profile
end LogRank.Chief

namespace LogRank.RelativeNormalizer

/-- The stability property used in the block induction. -/
lemma stable_of_threshold {r : ℕ} {B : ℝ} (hb : 10^4 * (1 + Real.log (r:ℝ))^2 ≤ B) :
    Stable r B := fun _ _ _ h U hi => h.low_index_of U hi le_rfl hb

end LogRank.RelativeNormalizer
