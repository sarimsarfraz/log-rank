module
public import LogRank.PPTTable.Spec

/-! Mixing and symmetrizing without increasing average information. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Table
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Set

variable {X : Type} [Fintype X] {μ : Law X} {B C : ℝ} {p q : X × X → ℝ}

variable {a b : ℝ}

lemma Raw.mix (hp : Raw μ p) (hq : Raw μ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) : Raw μ (a • p + b • q) := by
  refine ⟨fun z => add_nonneg (mul_nonneg ha (hp.1 z)) (mul_nonneg hb (hq.1 z)),?_,?_⟩
  · intro x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum,
      hp.2.1,hq.2.1,← add_mul,hs,one_mul]
  · intro y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum,
      hp.2.2,hq.2.2,← add_mul,hs,one_mul]

lemma cost_mix (hp : Raw μ p) (hq : Raw μ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    cost μ (a • p + b • q) ≤ a*cost μ p + b*cost μ q := by
  rw [cost_eq,cost_eq,cost_eq,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have ht := concaveOn_negMulLog.2 (show p z ∈ Ici (0:ℝ) from hp.1 z)
    (show q z ∈ Ici (0:ℝ) from hq.1 z) ha hb hs
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ht ⊢
  linarith only [ht]

lemma mix_mem (hp : p ∈ feasible μ B) (hq : q ∈ feasible μ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    a • p + b • q ∈ feasible μ (a*B+b*C) := by
  refine ⟨hp.1.mix hq.1 ha hb hs,fun x y => ?_,
    (cost_mix hp.1 hq.1 ha hb hs).trans (add_le_add
      (mul_le_mul_of_nonneg_left hp.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2 hb))⟩
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      hp.2.1 x y,hq.2.1 x y]

lemma convex (μ : Law X) (B : ℝ) : Convex ℝ (feasible μ B) := by
  intro p hp q hq a b ha hb hs
  have h := mix_mem hp hq ha hb hs
  rwa [← add_mul,hs,one_mul] at h

lemma relax (hp : p ∈ feasible μ B) (h : B ≤ C) : p ∈ feasible μ C :=
  ⟨hp.1,hp.2.1,hp.2.2.trans h⟩

def sym (p : X × X → ℝ) := (1/2:ℝ) • p + (1/2:ℝ) • (p ∘ Prod.swap)

lemma sym_mem (hp : Raw μ p) (h : cost μ p ≤ B) : sym p ∈ feasible μ B := by
  have hp' : Raw μ (p ∘ Prod.swap) := ⟨fun z => hp.1 z.swap,hp.2.2,hp.2.1⟩
  have he : cost μ (p ∘ Prod.swap) = cost μ p := by
    unfold cost
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
    simp only [Function.comp_apply,Prod.swap_prod_mk,mul_comm]
  refine ⟨hp.mix hp' (by norm_num) (by norm_num) (by norm_num),?_,
    (cost_mix hp hp' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by norm_num)).trans ?_⟩
  · intro x y
    exact add_comm _ _
  rw [he]
  linarith only [h]

end LogRank.PPT.Table
