module
public import LogRank.LinearNormalizer.Outer
public import LogRank.LinearNormalizer.Adjoint

/-! Cost of imposing an inner action on a single component. -/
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

variable {L C : Subgroup D} {s : Finset (Subgroup D)}

/-- An element acts on L by conjugation from L exactly when it belongs
to the product of L and its centralizer. -/
def inside (L : Subgroup D) : Subgroup D := L ⊔ centralizer L

omit [Fintype D] in
lemma inside_le (L : Subgroup D) : inside L ≤ normalizer (L : Set D) :=
  sup_le le_normalizer (centralizer_le_normalizer _)

omit [Fintype D] in
lemma inner_inside (L : Subgroup D) (g : normalizer (L : Set D))
    (hg : L.normalizerMonoidHom g ∈ (MulAut.conj (G := L)).range) : (g:D) ∈ inside L := by
  obtain ⟨x,hx⟩ := hg
  have hm : (x:D)⁻¹ * g ∈ centralizer L := by
    refine mem_centralizer_iff.mpr fun y hy => ?_
    have he := congrArg (fun e : MulAut L => (e ⟨y,hy⟩ : D)) hx
    change (x:D) * y * (x:D)⁻¹ = (g:D) * y * (g:D)⁻¹ at he
    have hi : MulAut.conj ((x:D)⁻¹ * g) y = y := by
      rw [map_mul,MulAut.mul_apply,show MulAut.conj (g:D) y = MulAut.conj (x:D) y from he.symm,
        ← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hi
    exact hi.symm
  have ht : (x:D) * ((x:D)⁻¹ * g) ∈ inside L :=
    (inside L).mul_mem ((show L ≤ inside L from le_sup_left) x.2)
      ((show centralizer L ≤ inside L from le_sup_right) hm)
  rwa [mul_inv_cancel_left] at ht

lemma normalizer_index (hs : Stable s) (hl : L ∈ s) :
    (normalizer (L : Set D)).index ≤ s.card := by
  let F (a : D ⧸ normalizer (L : Set D)) : s := ⟨turn a.out L,hs L hl a.out⟩
  have hi : Function.Injective F := by
    intro a b he
    have hh : turn a.out L = turn b.out L := congrArg Subtype.val he
    have hm : a.out⁻¹ * b.out ∈ normalizer (L : Set D) := by
      apply mem_normalizer_iff_map_conj_eq.mpr
      change turn _ L = L
      rw [turn_mul,← hh,← turn_mul,inv_mul_cancel,turn_one]
    exact (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.mpr hm).trans
      (QuotientGroup.out_eq' b))
  have hh := Nat.card_le_card_of_injective _ hi
  rwa [Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe] at hh

lemma inside_index (hs : Stable s) (hl : L ∈ s) :
    (inside L).index ≤ outerIndex L * s.card := by
  rw [← relIndex_mul_index (inside_le L)]
  exact Nat.mul_le_mul (index_bound L.normalizerMonoidHom _ _
    (fun g hg => mem_subgroupOf.mpr (inner_inside L g hg))) (normalizer_index hs hl)

/-- Only the individual central quotients of the components need to be controlled. -/
def Controlled (s : Finset (Subgroup D)) (B : ℝ) : Prop :=
  ∀ L ∈ s, Small (L ⧸ center L) B ∨ ∃ k : ℕ, 7 ≤ k ∧
    Nonempty ((L ⧸ center L) ≃* alternatingGroup (Fin k))

theorem inside_log (hd : Controlled s B) (hb : 1 ≤ B) (hc : Core C s) (hl : L ∈ s) :
    log ((inside L).index:ℝ) ≤ 2 * B^2 + s.card := by
  have hf := hc.components L hl
  let _ := hf.simple
  have hq := simple_outer hb hf.factor_nonabelian (hd L hl)
  have ho : 0 < outerIndex L := index_pos
  have hs : 0 < s.card := card_pos.mpr ⟨L,hl⟩
  refine (log_nat_mono index_pos (inside_index hc.stable hl)).trans ?_
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr ho.ne') (Nat.cast_ne_zero.mpr hs.ne')]
  refine add_le_add ((log_nat_mono ho (outer_index_quotient hf.perfect_top)).trans hq) ?_
  exact (log_le_sub_one_of_pos (Nat.cast_pos.mpr hs)).trans (sub_le_self _ zero_le_one)

end LogRank.LinearNormalizer
