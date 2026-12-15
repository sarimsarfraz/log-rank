module
public import LogRank.TangentArity.Flat
public import LogRank.TangentArity.High

/-! The covariance on the first output of a cut. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X V Z Y W : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype W]
  {μ : Law X} {P c r : ℝ} (a : Signal μ V) (T : Matrix (Z × Y) V ℝ)

def front : Mat Z :=
  ∑ x, μ x • (block T (a.v x) * (block T (a.v x))ᵀ)

omit [Fintype Z] in
lemma front_psd : (front a T).PosSemidef := by
  refine posSemidef_sum _ fun x _ => ?_
  exact (by simpa only [transpose_transpose] using
    gram_psd (block T (a.v x))ᵀ : (block T (a.v x) * (block T (a.v x))ᵀ).PosSemidef).smul
      (μ.nn x)

lemma front_quad (z : Z → ℝ) :
    quad (front a T) z = μ.E (fun x => vnorm ((block T (a.v x))ᵀ *ᵥ z)^2) := by
  simp only [front,quad_sum,Law.E]
  refine sum_congr rfl fun x _ => ?_
  rw [quad_smul,vnorm_sq,← quad_gram,transpose_transpose]

lemma flat_iff [DecidableEq Z] : Flat a T c ↔ Dom (front a T) (c • (1:Mat Z)) := by
  simp only [Flat,Dom,front_quad,quad_smul,quad_one]

lemma front_image (A : Matrix W Z ℝ) :
    (Aᵀ * A * front a T).trace = μ.E (fun x => hs2 (A * block T (a.v x))) := by
  simp only [front,Matrix.mul_sum,trace_sum,Law.E]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,hs2_tr,transpose_mul]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle,← Matrix.mul_assoc]

lemma front_trace :
    (front a T).trace = μ.E (fun x => vnorm (T *ᵥ a.v x)^2) := by
  simp only [front,trace_sum,Law.E]
  exact sum_congr rfl fun x _ => by
    rw [trace_smul,smul_eq_mul,← hs2_trace,block,asMat_cost,vnorm_sq]

variable {T} {a}

lemma front_bound (h : Op T P) : (front a T).trace ≤ P^2 := by
  rw [front_trace]
  refine μ.E_le_of_forall_le fun x hx => ?_
  simpa only [vnorm_sq,a.unit x hx,mul_one] using h.quad (a.v x)

def project (A : Matrix W Z ℝ) (T : Matrix (Z × Y) V ℝ) :=
  (A ⊗ₖ (1:Mat Y))*T

omit [Fintype W] in
lemma project_block (A : Matrix W Z ℝ) (v : V → ℝ) :
    block (project A T) v = A * block T v := by
  rw [project,block,← mulVec_mulVec,asMat_mul,transpose_one,Matrix.mul_one,block]

omit [Fintype W] in
lemma project_front (A : Matrix W Z ℝ) :
    front a (project A T) = A * front a T * Aᵀ := by
  simp only [front,project_block,transpose_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

lemma project_op {A : Matrix W Z ℝ} (ha : Op A 1) (ht : Op T P) :
    Op (project A T) P := by
  exact (ha.kron (Op.one Y) |>.mono (by norm_num : (1:ℝ)*1 ≤ 1)).on_left ht

lemma project_energy (A : Matrix W Z ℝ) :
    μ.E (fun x => vnorm (project A T *ᵥ a.v x)^2) =
      μ.E (fun x => hs2 (A * block T (a.v x))) := by
  rw [← front_trace,project_front,← front_image,trace_mul_cycle]

omit [Fintype V] [Fintype W] in
lemma project_row (A : Matrix W Z ℝ) (y : Y → ℝ) :
    rowMap (project A T) y = A * rowMap T y := by
  ext i b
  simp only [rowMap,of_apply,project,Matrix.mul_apply,Fintype.sum_prod_type,
    kron_entry,Matrix.one_apply,ite_mul,mul_ite,mul_zero,zero_mul,Finset.mul_sum]
  rw [sum_comm]
  simp [mul_left_comm]

lemma RowCap.project {A : Matrix W Z ℝ} (h : RowCap T r) (ha : Op A 1) :
    RowCap (Cut.project A T) r := by
  intro y
  rw [project_row]
  simpa only [one_pow,one_mul] using (ha.hs_left (rowMap T y)).trans
    (mul_le_mul_of_nonneg_left (h y) (sq_nonneg 1))

lemma High.flat [DecidableEq Z] (h : High (front a T) c) :
    Flat a (project (1-h.Q) T) c := by
  rw [flat_iff,project_front,transpose_sub,transpose_one,h.symm]
  exact h.upper

end LogRank.TangentArity.Cut
