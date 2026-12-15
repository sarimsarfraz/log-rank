module
public import LogRank.TangentArity.Fold

/-! Replacing an anchor covariance by a larger known square. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X I W Y V Z : Type} [Fintype X] [Fintype I] [Fintype W] [Fintype Y] [Fintype V]
  [Fintype Z] {d : ℝ} {μ : Law X} {a : Signal μ V}
  {C : Mat V} {T : Matrix (Z × Y) V ℝ}

def Upper (a : Signal μ V) (C : Mat V) : Prop := Dom (second μ a.v) (C*Cᵀ)

lemma Upper.image (h : Upper a C) (A : Matrix Z V ℝ) :
    μ.E (fun x => vnorm (A *ᵥ a.v x)^2) ≤ hs2 (A*C) := by
  have hg := h.pair (gram_psd A)
  rw [trace_mul_comm,trace_mul_comm (C*Cᵀ)] at hg
  rw [← Matrix.mul_assoc _ C,trace_mul_cycle _ _ Cᵀ] at hg
  simpa only [vnorm_sq,← quad_gram,trace_second,hs2_tr,transpose_mul,
    Matrix.mul_assoc] using hg

lemma Upper.energy [DecidableEq I] (h : Upper a C)
    (A : Matrix (W × Y) (I × V) ℝ) (J : Mat (I × W)) :
    μ.E (fun x => vnorm (project J (view d A) *ᵥ a.v x)^2) ≤
      hs2 (project J (view d (A * ((1:Mat I) ⊗ₖ C)))) := by
  rw [← view_right,project,project,← Matrix.mul_assoc]
  exact h.image _

def inspectFront (T : Matrix (Z × Y) V ℝ) (z : Z → ℝ) : Matrix Y V ℝ :=
  Matrix.of fun y v => ∑ i, z i * T (i,y) v

omit [Fintype Y] in
lemma inspectFront_act (T : Matrix (Z × Y) V ℝ) (z : Z → ℝ) (v : V → ℝ) :
    inspectFront T z *ᵥ v = (block T v)ᵀ *ᵥ z := by
  ext y
  simp only [inspectFront,block,asMat,of_apply,mulVec_apply,dotProduct,transpose_apply,
    Matrix.row_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring

omit [Fintype Y] in
lemma inspectFront_comp (T : Matrix (Z × Y) V ℝ) (z : Z → ℝ) (C : Mat V) :
    inspectFront (T*C) z = inspectFront T z * C := by
  ext i j
  simp only [inspectFront,of_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

lemma Upper.front (h : Upper a C) (z : Z → ℝ) :
    μ.E (fun x => vnorm ((block T (a.v x))ᵀ *ᵥ z)^2) ≤ hs2 (inspectFront (T*C) z) := by
  rw [inspectFront_comp]
  simpa only [inspectFront_act] using h.image (inspectFront T z)

end LogRank.TangentArity.Cut
