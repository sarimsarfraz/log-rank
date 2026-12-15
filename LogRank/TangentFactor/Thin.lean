module
public import LogRank.TangentFactor.Companion

/-!
# Discarding directions with small total coefficient norm
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {T : Matrix (V × W) U ℝ} {δ : ℝ}

def frontRows (T : Matrix (V × W) U ℝ) : Matrix (W × U) V ℝ :=
  Matrix.of fun i v => T (v,i.1) i.2

lemma frontRows_trace (T : Matrix (V × W) U ℝ) :
    ((frontRows T)ᵀ * frontRows T).trace = hs2 T := by
  rw [← hs2_tr,← hs2_transpose]
  simp only [hs2,frontRows,transpose_apply,of_apply,Fintype.sum_prod_type]

lemma frontRows_quad (T : Matrix (V × W) U ℝ) (z : V → ℝ) :
    quad ((frontRows T)ᵀ * frontRows T) z = hs2 (inspectFront T z) := by
  rw [quad_gram,dot_sq,Fintype.sum_prod_type]
  simp only [frontRows,inspectFront,hs2,mulVec_apply,dotProduct,Matrix.row_apply,of_apply]
  simp only [mul_comm]

lemma low_test (T : Matrix (V × W) U ℝ) (δ : ℝ)
    (h : High ((frontRows T)ᵀ * frontRows T) (δ^2))
    {x : U → ℝ} {z : V → ℝ} (hx : vnorm x ≤ 1) (hz : vnorm z ≤ 1) (he : 0 ≤ δ) :
    vnorm (test T x ((1-h.Q) *ᵥ z)) ≤ δ := by
  have hl := h.upper z
  rw [quad_smul,quad_one,← vnorm_sq] at hl
  have hs : (1-h.Q)ᵀ = 1-h.Q := by rw [transpose_sub,transpose_one,h.symm]
  have hw : quad ((1-h.Q)*((frontRows T)ᵀ*frontRows T)*(1-h.Q)) z =
      hs2 (inspectFront T ((1-h.Q) *ᵥ z)) := by
    rw [← frontRows_quad,quad,quad,← mulVec_mulVec,← mulVec_mulVec,mv_dot,hs]
  rw [hw] at hl
  apply le_of_sq_le_sq _ he
  rw [test,← inspectFront_act]
  exact (hs_action _ hx).trans (hl.trans
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (vnorm_nn _) hz)))

/-- The first projection shrinks the slot before the covariance comparison.
Its error is uniform on both input unit balls. -/
structure Thin (T : Matrix (V × W) U ℝ) (δ : ℝ) where
  Z : Type
  [fin : Fintype Z]
  A : Matrix V Z ℝ
  op : Op A 1
  size : δ^2 * Fintype.card Z ≤ (Fintype.card U:ℝ)
  lost : ∀ {x : U → ℝ} {z : V → ℝ}, vnorm x ≤ 1 → vnorm z ≤ 1 →
    vnorm (test T x (z - A *ᵥ (Aᵀ *ᵥ z))) ≤ δ

attribute [instance] Thin.fin

def thin (ht : Small T) (he : 0 ≤ δ) : Thin T δ := by
  let H := High.make (gram_psd (frontRows T)) (sq_nonneg δ)
  apply Classical.choice
  obtain ⟨Z,hZ,A,hA,hQ,hsize⟩ := H.budget
  refine ⟨⟨Z,A,hA,?_,?_⟩⟩
  · rw [frontRows_trace] at hsize
    have hb := (Op.of_small ht).transpose.hs_bound
    rw [hs2_transpose,one_pow,mul_one] at hb
    exact hsize.trans hb
  · intro x z hx hz
    have hl := low_test T δ H hx hz he
    rwa [sub_mulVec,one_mulVec,hQ,← mulVec_mulVec] at hl

end LogRank.TangentArity.Prune

