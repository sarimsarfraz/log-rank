module
public import LogRank.PermNormalizer.Primitive
public import LogRank.AltIndex.Large

/-!
# Composition profile for a low-index alternating subgroup

A large alternating subgroup supported on W is precisely the kernel
of the restriction to the complement of W. This complement has at
most twenty times the logarithmic index many letters.
-/

@[expose] public section
noncomputable section
namespace LogRank.RelativeNormalizer
open PermNormalizer Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}

open AltProjective Equiv Finset
open scoped Pointwise

variable [Fintype α] [DecidableEq α] (U : Subgroup (alternatingGroup α))

lemma profile_restrict {W : Finset α} (hw : 7 ≤ W.card) (ha : AA W ≤ U)
    (hs : ∀ g ∈ U, g • W = W) (hc : (Wᶜ.card:ℝ)^2 ≤ B) :
    Profile U B := by
  let V : Set α := (W:Set α)ᶜ
  let L := stabilizer (alternatingGroup α) V
  have hu : U ≤ L := by
    intro g hg
    apply mem_stabilizer_iff.mpr
    rw [show V = (W : Set α)ᶜ from rfl,Set.smul_set_compl,← coe_smul_finset,hs g hg]
  let f := (toPermHom L V).comp (Subgroup.inclusion hu)
  have he (g : U) : g ∈ f.ker ↔ g.val ∈ AA W := by
    rw [mem_AA,MonoidHom.mem_ker]
    constructor
    · intro h x hx
      by_contra hnot
      have hm := DFunLike.congr_fun h (⟨x,hnot⟩ : V)
      exact Perm.mem_support.mp hx (congrArg Subtype.val hm)
    intro hx
    apply Perm.ext
    intro x
    apply Subtype.ext
    by_contra hne
    exact x.property (hx (Perm.mem_support.mpr hne))
  have hk : f.ker = (AA W).subgroupOf U := Subgroup.ext he
  apply Profile.extension f.rangeRestrict f.rangeRestrict_surjective
  · have hker : f.rangeRestrict.ker = f.ker := by
      ext x
      exact ⟨fun h => congrArg (fun y : f.range => y.val) (MonoidHom.mem_ker.mp h),
        fun h => MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp h))⟩
    rw [hker,hk]
    have hw' : 7 ≤ Fintype.card ↥W := by simpa using hw
    have hW : 5 ≤ Nat.card ↥W := by rw [Nat.card_eq_fintype_card]; omega
    let := alternatingGroup.isSimpleGroup hW
    have hp := simple_profile (B := B) hw' (Fintype.equivFin ↥W).altCongrHom
    have hA : Profile (AA W) B := hp.of_surjective _ (alternatingGroup.ofSubtype W).rangeRestrict_surjective
    let e := (subgroupOfEquivOfLe ha).symm
    exact hA.of_surjective e.toMonoidHom e.surjective
  · apply Profile.of_small
    apply Small.subgroup
    apply Small.of_order
    refine (log_card_perm V).trans ?_
    have hh : Nat.card V = Wᶜ.card := by
      rw [show V = (↑(Wᶜ) : Set α) from (coe_compl W).symm,Nat.card_eq_fintype_card]
      exact Fintype.card_coe _
    rwa [hh]

theorem alternating_low (hi : U.index ≤ r) (hb : 10^4 * (1+log (r:ℝ))^2 ≤ B) :
    Profile U B := by
  have hlog := log_nat_mono index_pos hi
  have h0 := log_natCast_nonneg r
  by_cases h : 100 * (1 + log (U.index:ℝ)) ≤ (Fintype.card α:ℝ)
  · obtain ⟨W,hW,_,ha,hg⟩ := AltIndex.large U h
    have h₁ : 7 ≤ W.card := by
      have hh : (W.card:ℝ) + Wᶜ.card = Fintype.card α := by
        exact_mod_cast card_add_card_compl W
      have hh' : (7:ℝ) ≤ W.card := by
        linarith only [hh,hW,h,log_natCast_nonneg U.index]
      exact_mod_cast hh'
    refine profile_restrict U h₁ ha (fun g hgu => hg g fun k hk =>
      U.mul_mem (U.mul_mem hgu hk) (U.inv_mem hgu)) ?_
    have h₂ : (Wᶜ.card:ℝ) ≤ 100 * (1+log (r:ℝ)) := by linarith
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2).trans (by linarith)
  apply Profile.of_small
  apply Small.subgroup
  apply Small.of_order
  have hc : Nat.card (alternatingGroup α) ≤ Nat.card (Perm α) :=
    Nat.card_le_card_of_injective _ (alternatingGroup α).subtype_injective
  refine (log_nat_mono Nat.card_pos hc).trans ((log_card_perm α).trans ?_)
  rw [Nat.card_eq_fintype_card]
  have h₂ : (Fintype.card α:ℝ) ≤ 100 * (1 + log (r:ℝ)) := by linarith
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2).trans (by linarith)

end LogRank.RelativeNormalizer
