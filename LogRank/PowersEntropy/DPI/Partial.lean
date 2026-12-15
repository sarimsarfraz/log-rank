module
public import LogRank.PowersEntropy.DPI.Path

/-! Partial trace preserves support inclusion and decreases relative entropy. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
lemma ptr_eq_sum (A : Mat (ι × κ)) :
    ptr A = ∑ i : ι, A.submatrix (Prod.mk i) (Prod.mk i) := by
  ext j k
  simp [ptr,Matrix.sum_apply]

omit [Fintype κ] in
lemma ptr_psd {A : Mat (ι × κ)} (h : A.PosSemidef) : (ptr A).PosSemidef := by
  rw [ptr_eq_sum]
  exact posSemidef_sum _ fun i _ => h.submatrix _

lemma trace_ptr (A : Mat (ι × κ)) : (ptr A).trace = A.trace := by
  simp only [ptr,Matrix.trace,diag_apply,of_apply,Fintype.sum_prod_type]
  exact sum_comm

def State.marginal (ρ : State (ι × κ)) : State κ :=
  ⟨ptr ρ.A,ptr_psd ρ.psd,(trace_ptr ρ.A).trans ρ.tr⟩

def embedVec [DecidableEq ι] (i : ι) (v : κ → ℝ) (t : ι × κ) : ℝ :=
  if i = t.1 then v t.2 else 0

def embedMat [DecidableEq ι] (Y : Mat κ) : Mat (ι × κ) :=
  Matrix.of fun s t => if s.1 = t.1 then Y s.2 t.2 else 0

variable [DecidableEq ι]

lemma quad_ptr (A : Mat (ι × κ)) (v : κ → ℝ) :
    quad (ptr A) v = ∑ i, quad A (embedVec i v) := by
  rw [ptr_eq_sum,quad_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [quad,dotProduct,mulVec,Fintype.sum_prod_type,embedVec,ite_mul,mul_ite]

lemma State.AC.marginal {ρ σ : State (ι × κ)} (h : ρ.AC σ) :
    ρ.marginal.AC σ.marginal := by
  intro v hv
  change quad (ptr σ.A) v = 0 at hv
  change quad (ptr ρ.A) v = 0
  rw [quad_ptr] at hv ⊢
  exact sum_eq_zero fun i hi => h _ ((sum_eq_zero_iff_of_nonneg
    (fun i _ => quad_nonneg σ.psd (embedVec i v))).mp hv i hi)

lemma embed_mul (Y Z : Mat κ) :
    embedMat (ι := ι) (Y * Z) = embedMat Y * embedMat Z := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = k
  · simp [embedMat,h,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  simp [embedMat,h,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

omit [Fintype ι] [Fintype κ] in
lemma embed_transpose (Y : Mat κ) : embedMat (ι := ι) Yᵀ = (embedMat Y)ᵀ := by
  ext s t
  simp only [embedMat,of_apply,transpose_apply,eq_comm]

lemma trace_embed (Y : Mat κ) (A : Mat (ι × κ)) :
    (embedMat Y * A).trace = (Y * ptr A).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    embedMat,ptr,of_apply,ite_mul,zero_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp

theorem State.rel_dpi [DecidableEq κ] {ρ σ : State (ι × κ)} (h : ρ.AC σ) :
    ρ.marginal.rel σ.marginal ≤ ρ.rel σ := by
  apply DPI.dpi_of_value h h.marginal
  intro t _ _ Y
  refine ⟨embedMat Y,le_of_eq ?_⟩
  simp only [DPI.value,← embed_transpose,← embed_mul,trace_embed,State.marginal]

end LogRank.PowersEntropy
