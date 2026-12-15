module
public import LogRank.Sections.Estimate
public import LogRank.AltAut.Split

/-! Outer automorphisms detected on the simple central quotient. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {G H D : Type} [Group G] [Group H] [Group D]


open Sections

/-- Automorphism induced on the central quotient. -/
def onSimple (G : Type) [Group G] : MulAut G →* MulAut (G ⧸ center G) where
  toFun e := QuotientGroup.congr _ _ e (map_center_eq e)
  map_one' := by
    apply MulEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) y
    rfl
  map_mul' e f := by
    apply MulEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) y
    rfl

lemma onSimple_val (e : MulAut G) (x : G) :
    onSimple G e (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (e x) := rfl

lemma onSimple_conj (x : G) :
    onSimple G (MulAut.conj x) = MulAut.conj (QuotientGroup.mk' _ x) := by
  apply MulEquiv.ext
  intro y
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (center G) y
  rw [onSimple_val,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

/-- Central differences are killed by perfectness. -/
lemma onSimple_injective (hp : _root_.commutator G = ⊤) :
    Function.Injective (onSimple G) := by
  rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff]
  intro e he
  have hc (x : G) : x⁻¹ * e x ∈ center G := by
    apply QuotientGroup.eq.mp
    change QuotientGroup.mk' (center G) x = QuotientGroup.mk' (center G) (e x)
    rw [← onSimple_val,MonoidHom.mem_ker.mp he,MulAut.one_apply]
  let j : G →* center G := {
    toFun x := ⟨x⁻¹ * e x,hc x⟩
    map_one' := Subtype.ext (by change 1⁻¹ * e 1 = 1; simp)
    map_mul' x y := by
      apply Subtype.ext
      change (x*y)⁻¹ * e (x*y) = (x⁻¹*e x)*(y⁻¹*e y)
      rw [map_mul,mul_inv_rev,mul_assoc,← mul_assoc x⁻¹,← mul_assoc y⁻¹,mem_center_iff.mp (hc x) y⁻¹,
        mul_assoc]
  }
  have hh := Group.Abelianization.commutator_le_ker j
  rw [hp] at hh
  exact mem_bot.mpr (MulEquiv.ext fun x =>
    (inv_mul_eq_one.mp (congrArg Subtype.val (MonoidHom.mem_ker.mp (hh (mem_top x))))).symm)

def outerIndex (G : Type) [Group G] : ℕ := (MulAut.conj (G := G)).range.index

lemma outer_index_equiv (e : G ≃* H) : outerIndex G = outerIndex H := by
  have he : (MulAut.congr e).toMonoidHom.comp MulAut.conj =
      MulAut.conj.comp e.toMonoidHom := by
    ext x y
    change e (x * e.symm y * x⁻¹) = e x * y * (e x)⁻¹
    rw [map_mul,map_mul,map_inv,e.apply_symm_apply]
  have h := congrArg MonoidHom.range he
  rw [MonoidHom.range_comp,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr
    (show Function.Surjective e.toMonoidHom from e.surjective),
    Subgroup.map_top] at h
  exact ((MulAut.conj (G := G)).range.index_map_equiv
    (MulAut.congr e)).symm.trans (congrArg Subgroup.index h)

lemma index_bound [Finite H] (f : G →* H) (N : Subgroup H) (K : Subgroup G)
    (h : ∀ x, f x ∈ N → x ∈ K) : K.index ≤ N.index := by
  let F (x : G ⧸ K) : H ⧸ N := QuotientGroup.mk (f x.out)
  have hh : Function.Injective F := by
    intro x y he
    have hm := QuotientGroup.eq.mp he
    have ht : x.out⁻¹ * y.out ∈ K := h _ (by rw [map_mul,map_inv]; exact hm)
    exact (QuotientGroup.out_eq' x).symm.trans ((QuotientGroup.eq.mpr ht).trans
      (QuotientGroup.out_eq' y))
  exact Nat.card_le_card_of_injective F hh

lemma outer_index_quotient [Finite G] (hp : _root_.commutator G = ⊤) :
    outerIndex G ≤ outerIndex (G ⧸ center G) := by
  apply index_bound (onSimple G)
  rintro e ⟨x,hx⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) x
  exact ⟨x,onSimple_injective hp ((onSimple_conj x).trans hx)⟩

open Interaction.Refine

lemma aut_log (G : Type) [Group G] [Finite G] :
    log (Nat.card (MulAut G):ℝ) ≤ 2 * log (Nat.card G:ℝ)^2 := by
  obtain ⟨X,_,hg,hc⟩ := relative_generators (bot_le : (⊥ : Subgroup G) ≤ ⊤)
  rw [sup_bot_eq] at hg
  rw [relIndex_bot_left,Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv] at hc
  let F (e : MulAut G) (x : X) := e x
  have hi : Function.Injective F := by
    intro e f hh
    exact Interaction.Solvable.aut_eq (top_unique hg) (fun x hx => congrFun hh ⟨x,hx⟩)
  have hbound := Nat.card_le_card_of_injective F hi
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥X),Fintype.card_coe] at hbound
  refine (log_nat_mono Nat.card_pos hbound).trans ?_
  rw [Nat.cast_pow,log_pow]
  exact (mul_le_mul_of_nonneg_right (log_generator_count hc)
    (log_natCast_nonneg _)).trans_eq (by ring)

lemma simple_outer [Finite G] [IsSimpleGroup G] {B : ℝ} (hb : 1 ≤ B)
    (hn : ¬ IsMulCommutative G) (hd : Small G B ∨ ∃ k : ℕ, 7 ≤ k ∧
      Nonempty (G ≃* alternatingGroup (Fin k))) :
    log (outerIndex G:ℝ) ≤ 2 * B^2 := by
  rcases hd with hs|⟨k,hk,⟨e⟩⟩
  · have hh := hs ⊤ G hn (Subgroup.topEquiv (G := G)).toMonoidHom
      (Subgroup.topEquiv (G := G)).surjective
    have hi : outerIndex G ≤ Nat.card (MulAut G) := by
      rw [← index_bot]
      exact index_antitone bot_le
    exact ((log_nat_mono (show 0 < outerIndex G from index_pos) hi).trans
      (aut_log G)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (log_natCast_nonneg _) hh _) (by norm_num))
  rw [outer_index_equiv e,outerIndex,AltAut.inner_index (by rwa [Fintype.card_fin])]
  norm_num
  nlinarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

end LogRank.LinearNormalizer
