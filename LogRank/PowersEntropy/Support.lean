module
public import LogRank.PowersEntropy.DPI.Measurement

/-! The support test succeeds with certainty and its trace equals the real rank. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι X : Type} [Fintype ι] [Fintype X]

lemma Ensemble.col_state (e : Ensemble X ι) (i : ι) :
    e.state.A.col i = ∑ x, (e.μ x * e.s x i) • e.s x := by
  ext j
  simp only [Matrix.col,transpose_apply,Ensemble.state,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    projector,vecMulVec_apply,Finset.sum_apply,Pi.smul_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma Ensemble.rank_le (e : Ensemble X ι) (V : Submodule ℝ (ι → ℝ))
    (h : ∀ x, 0 < e.μ x → e.s x ∈ V) :
    e.state.A.rank ≤ Module.finrank ℝ V := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  rw [e.col_state]
  refine V.sum_mem fun x _ => ?_
  rcases (e.μ.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_smul]
    exact V.zero_mem
  exact V.smul_mem _ (h x hx)

lemma Ensemble.rank_le_span (e : Ensemble X ι) :
    e.state.A.rank ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range e.s)) :=
  e.rank_le _ fun x _ => Submodule.subset_span (Set.mem_range_self x)

variable [DecidableEq ι]

def yesNo (F : Mat ι) (hs : Fᵀ = F) (he : F * F = F) : Measurement Bool ι where
  F b := if b then F else 1 - F
  symm b := by cases b <;> simp [transpose_sub,hs]
  idem b := by cases b <;> simp [sub_mul,mul_sub,he]
  orth b c h := by cases b <;> cases c <;> simp_all [sub_mul,mul_sub]
  total := by simp

namespace State

variable (ρ : State ι)

def supportDiag (i : ι) : ℝ := if ρ.eigen i ≠ 0 then 1 else 0

def support : Mat ι := ρ.U * diagonal ρ.supportDiag * ρ.Uᵀ

lemma support_symm : ρ.supportᵀ = ρ.support := by
  rw [support,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,
    Matrix.mul_assoc]

lemma support_idem : ρ.support * ρ.support = ρ.support := by
  rw [support,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (ρ.U * diagonal _),ρ.U_left,Matrix.mul_one,
    Matrix.mul_assoc ρ.U,diagonal_mul_diagonal]
  have he : (fun i => ρ.supportDiag i * ρ.supportDiag i) = ρ.supportDiag := by
    ext i
    simp [supportDiag]
  rw [he]

lemma support_full : ρ.support * ρ.A = ρ.A := by
  rw [← ρ.spectral,support,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (ρ.U * diagonal _),ρ.U_left,Matrix.mul_one,
    Matrix.mul_assoc ρ.U,diagonal_mul_diagonal]
  have he : (fun i => ρ.supportDiag i * ρ.eigen i) = ρ.eigen := by
    ext i
    by_cases h : ρ.eigen i = 0 <;> simp [supportDiag,h]
  rw [he]

lemma trace_support : ρ.support.trace = (ρ.A.rank:ℝ) := by
  rw [support,trace_mul_cycle,ρ.U_left,one_mul,trace_diagonal,rank_eq]
  simp only [supportDiag,Finset.sum_boole]

def test : Measurement Bool ι := yesNo ρ.support ρ.support_symm ρ.support_idem

lemma test_mass_true : ρ.test.mass ρ true = 1 := by
  change (ρ.support * ρ.A).trace = 1
  rw [ρ.support_full,ρ.tr]

lemma test_mass_false : ρ.test.mass ρ false = 0 := by
  change ((1 - ρ.support) * ρ.A).trace = 0
  rw [sub_mul,ρ.support_full,one_mul,sub_self,trace_zero]

lemma test_trace : (ρ.test.F true).trace = (ρ.A.rank:ℝ) := ρ.trace_support

lemma rel_nonneg (σ : State ι) (h : ρ.AC σ) : 0 ≤ ρ.rel σ :=
  (Law.KL_nonneg (ρ.test.law_ac h)).trans (ρ.test.dpi h)

end State
end LogRank.PowersEntropy
