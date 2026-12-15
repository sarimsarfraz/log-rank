module
public import LogRank.ScaleWeight.Basic

/-! Contraction of the weighted cut by an arbitrary test on one pair. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

def blocks (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (i : X × W) : Matrix Z U ℝ :=
  Matrix.of fun j k => √(μ i.1) * slice C (v i.1) (i.2,j) k

omit [Fintype W] [Fintype Z] in
lemma blocks_eval (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (y : U → ℝ) (i : X × W) (j : Z) :
    (blocks μ C v i *ᵥ y) j = √(μ i.1) * (C *ᵥ prodVec (v i.1) y) (i.2,j) := by
  rw [← slice_apply]
  simp only [blocks,mulVec_apply,dotProduct,Matrix.row_apply,of_apply,Finset.mul_sum,mul_assoc]

lemma blocks_energy (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (y : U → ℝ) :
    ∑ i, vnorm (blocks μ C v i *ᵥ y)^2 =
      μ.E (fun x => vnorm (C *ᵥ prodVec (v x) y)^2) := by
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type,blocks_eval,mul_pow,
    sq_sqrt (μ.nn _),Law.E,Finset.mul_sum]

lemma blocks_square (h : Op C R) (hv : Bdd μ v 1) :
    SquareSum (blocks μ C v) (R^2) := by
  intro y
  rw [blocks_energy,← mul_pow]
  apply μ.E_le_of_forall_le
  intro x hx
  apply pow_le_pow_left₀ (vnorm_nn _)
  exact h.eval (by rw [vnorm_prod]; exact mul_le_of_le_one_left (vnorm_nn _) (hv x hx))

lemma combine_op {F : I → Matrix Z U ℝ} (hr : 0 ≤ R) (hf : SquareSum F (R^2))
    (t : I → ℝ) : Op (combine F t) (R * vnorm t) := by
  refine ⟨mul_nonneg hr (vnorm_nn _),fun y => ?_⟩
  rw [combine,sum_mulVec]
  apply (vnorm_sum _ _).trans
  simp only [smul_mulVec,vnorm_scale]
  let q := fun i => vnorm (F i *ᵥ y)
  have hn : vnorm q ≤ R * vnorm y := by
    rw [vnorm_iff (mul_nonneg hr (vnorm_nn _)),dot_sq,mul_pow]
    exact hf y
  have he : vnorm (fun i => |t i|) = vnorm t := by simp [vnorm,dot_sq]
  change (fun i => |t i|) ⬝ᵥ q ≤ _
  rw [mul_right_comm,mul_comm]
  apply (le_abs_self _).trans
  apply (dot_bound _ _).trans
  rw [he]
  exact mul_le_mul_of_nonneg_left hn (vnorm_nn t)

omit [Fintype Z] in
lemma combo (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (s : X × W → ℝ) :
    pack μ (fun y => combine (blocks μ C v) s *ᵥ u y) = (flatten μ C v u)ᵀ *ᵥ s := by
  funext j
  simp only [pack,combine,sum_mulVec,Finset.sum_apply,smul_mulVec,Pi.smul_apply,
    smul_eq_mul,blocks_eval,Finset.mul_sum]
  rw [mulVec_apply,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.row_apply,transpose_apply,flatten,of_apply]
  ring

lemma combo_rev (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (s : X × Z → ℝ) :
    pack μ (fun x => combine (blocks μ (axes C) u) s *ᵥ v x) = flatten μ C v u *ᵥ s := by
  rw [combo,axes_flatten,transpose_transpose]

end LogRank.ScaleWeight
