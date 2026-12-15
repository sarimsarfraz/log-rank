module

public import LogRank.ScaleAlgebra.Realign

/-!
# Controlling the two sides of a crossing block by its marginals
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L U V W T : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Square-root bounds on both marginals of a Gram matrix. -/
structure MarginalBound (D : Mat (I × J)) (E : Mat I) (F : Mat J) : Prop where
  left : Dom (ptr (turn (Dᵀ * D))) (E * E)
  right : Dom (ptr (Dᵀ * D)) (F * F)

/-- A weighted contraction on product densities. -/
def ProductBound (P : Mat (I × J)) : Prop :=
  ∀ X : Mat I, X.PosSemidef → ∀ Y : Mat J, Y.PosSemidef →
    (P * (X ⊗ₖ Y) * Pᵀ).trace ≤ fnorm X * fnorm Y

lemma trace_action (P : Matrix K (I × J) ℝ) (X : Mat I) (Y : Mat J) :
    (P * (X ⊗ₖ Y) * Pᵀ).trace = probe (Pᵀ * P) X Y := by
  rw [probe,ip,symm_of_psd (gram_psd P),trace_mul_cycle]

variable [DecidableEq I] [DecidableEq J]

/-- Factor left after pulling the square roots of the marginal bounds onto a test. -/
def crossed (D : Mat (I × J)) {E : Mat I} {F : Mat J} (he : E.PosDef) (hf : F.PosDef) :=
  D * ((root he.posSemidef)⁻¹ ⊗ₖ (root hf.posSemidef)⁻¹)

lemma crossed_cancel (D : Mat (I × J)) {E : Mat I} {F : Mat J}
    (he : E.PosDef) (hf : F.PosDef) :
    crossed D he hf * (root he.posSemidef ⊗ₖ root hf.posSemidef) = D := by
  rw [crossed,Matrix.mul_assoc,← mul_kronecker_mul,left_inv (root_pd he),
    left_inv (root_pd hf),one_kronecker_one,Matrix.mul_one]

lemma cost_inverse {X E : Mat I} (hx : X.PosSemidef) (he : E.PosDef) :
    cost E ((root he.posSemidef)⁻¹ * X * ((root he.posSemidef)⁻¹)ᵀ) = fnorm X ^ 2 := by
  let P := (root he.posSemidef)⁻¹
  have h := cost_transport E X Pᵀ
  rw [transpose_transpose,inv_root_congr he] at h
  rw [h,cost,Matrix.mul_one,Matrix.mul_one,fnorm_sq,hs2_trace,symm_of_psd hx]

lemma crossed_product {D : Mat (I × J)} {E : Mat I} {F : Mat J}
    (he : E.PosDef) (hf : F.PosDef) (h : MarginalBound D E F) :
    ProductBound (crossed D he hf) := by
  intro X hx Y hy
  let P := (root he.posSemidef)⁻¹
  let Q := (root hf.posSemidef)⁻¹
  have ht : (crossed D he hf)ᵀ * crossed D he hf =
      (Pᵀ ⊗ₖ Qᵀ) * (Dᵀ * D) * (Pᵀ ⊗ₖ Qᵀ)ᵀ := by
    rw [crossed,transpose_mul,← kron_trans,transpose_transpose]
    simp only [Matrix.mul_assoc]
    rfl
  rw [trace_action,ht,probe_compress,transpose_transpose,transpose_transpose]
  apply real_square_of_square_le (mul_nonneg (fnorm_nn _) (fnorm_nn _))
  have hh := sandwich (gram_psd D) he.posSemidef hf.posSemidef
    h.left h.right (tr_congr P hx) (tr_congr Q hy)
  rw [cost_inverse hx he,cost_inverse hy hf,← mul_pow] at hh
  exact hh

omit [DecidableEq I] in
lemma gram_marginal_norm (w : Matrix (I × J) K ℝ) :
    fnorm (root (ptr_psd (cogram_psd w))) = fnorm w := by
  rw [fnorm,hs2_tr,root_gram,trace_ptr,fnorm,hs2_trace]

omit [DecidableEq J] in
lemma gram_other_norm (w : Matrix (I × J) K ℝ) :
    fnorm (root (ptr_psd (turn_psd (cogram_psd w)))) = fnorm w := by
  rw [fnorm,hs2_tr,root_gram,trace_ptr,fnorm,hs2_trace]
  congr 1
  exact Equiv.sum_comp (Equiv.prodComm J I) (fun i => (w * wᵀ) i i)

variable [Fintype U] [Fintype V] [Fintype W] [Fintype T]

omit [DecidableEq I] [DecidableEq J] in
/-- Two independent product witnesses suffice after crossing the bipartition. -/
lemma product_cut {c : ℝ} (hc : 0 ≤ c)
    (Z : Matrix ((I × K) × (J × L)) ((U × W) × (V × T)) ℝ)
    (w : Matrix (I × J) (U × V) ℝ) (v : Matrix (K × L) (W × T) ℝ)
    {P : Mat (I × K)} {Q : Mat (J × L)} (hp : ProductBound P) (hq : ProductBound Q)
    (hz : ∀ X : Mat (I × K), X.PosSemidef → ∀ Y : Mat (J × L), Y.PosSemidef →
      probe (Z * Zᵀ) X Y ≤ c * fnorm X * fnorm Y) :
    ip Z ((P ⊗ₖ Q) * interleave w v)^2 ≤ c * hs2 w * hs2 v := by
  let X := root (ptr_psd (turn_psd (cogram_psd w)))
  let Y := root (ptr_psd (turn_psd (cogram_psd v)))
  let A := root (ptr_psd (cogram_psd w))
  let B := root (ptr_psd (cogram_psd v))
  have hx : X.PosSemidef := root_psd _
  have hy : Y.PosSemidef := root_psd _
  have ha : A.PosSemidef := root_psd _
  have hb : B.PosSemidef := root_psd _
  have hs := kron_psd hx hy
  have ht := kron_psd ha hb
  have hl : Dom (ptr (turn (interleave w v * (interleave w v)ᵀ))) ((X ⊗ₖ Y) * (X ⊗ₖ Y)) := by
    rw [interleave_tr,interleave_mul,interleave_turn,interleave_ptr,
      ← mul_kronecker_mul,root_mul,root_mul]
    exact Dom.refl _
  have hk : Dom (ptr (interleave w v * (interleave w v)ᵀ)) ((A ⊗ₖ B) * (A ⊗ₖ B)) := by
    rw [interleave_tr,interleave_mul,interleave_ptr,← mul_kronecker_mul,root_mul,root_mul]
    exact Dom.refl _
  refine (dual_cut Z _ P Q hc hs ht hl hk hz).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hp X hx Y hy) hc) (hq A ha B hb)
    (tr_congr Q ht).trace_nonneg (mul_nonneg hc (mul_nonneg (fnorm_nn _) (fnorm_nn _)))).trans_eq ?_
  rw [gram_other_norm,gram_other_norm,gram_marginal_norm,gram_marginal_norm,
    ← fnorm_sq w,← fnorm_sq v]
  ring

#print axioms product_cut

end LogRank.ScaleAlgebra
