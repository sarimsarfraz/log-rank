module
public import LogRank.TangentArity.Spec
public import LogRank.TangentArity.Upper
public import LogRank.ScaleModel.Regular
public import LogRank.ScaleModel.Last
public import LogRank.ScaleModel.Tensor

/-!
# Compressing the complementary factor by a Gram square root
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]

/-- The vector paired with a companion after fixing the first factor. -/
def test (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) :=
  (block T x)ᵀ *ᵥ z

omit [Fintype W] in
lemma test_apply (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) (w : W) :
    test T x z w = ∑ v, z v * (T *ᵥ x) (v,w) := by
  simp only [test,Cut.block,asMat,mulVec_apply,dotProduct,Matrix.row_apply,transpose_apply,of_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma test_pair (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) (w : W → ℝ) :
    test T x z ⬝ᵥ w = (T *ᵥ x) ⬝ᵥ prodVec z w := by
  rw [dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [test_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun b _ => by rw [prodVec]; ring

lemma test_size (T : Matrix (V × W) U ℝ) (x : U → ℝ) [DecidableEq V] :
    ∑ i : V, vnorm (test T x (Pi.single i 1))^2 = vnorm (T *ᵥ x)^2 := by
  simp only [test,mulVec_single_one,vnorm_sq,dot_sq,Fintype.sum_prod_type,
    Matrix.col_apply,transpose_apply,Cut.block,asMat,of_apply]

lemma test_project (T : Matrix (V × W) U ℝ) (A : Matrix V Z ℝ)
    (x : U → ℝ) (z : Z → ℝ) :
    test (project Aᵀ T) x z = test T x (A *ᵥ z) := by
  rw [test,project_block,transpose_mul,transpose_transpose,← mulVec_mulVec,test]

def arrange (T : Matrix (V × W) U ℝ) : Matrix W (V × U) ℝ :=
  Matrix.of fun w i => T (i.1,w) i.2

omit [Fintype W] in
lemma arrange_act (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) :
    arrange T *ᵥ prodVec z x = test T x z := by
  funext w
  rw [test_apply,mulVec_apply,dotProduct,Fintype.sum_prod_type]
  simp only [arrange,Matrix.row_apply,of_apply,prodVec,mulVec_apply,dotProduct,mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun b _ => by ring

/-- The new companion has one coordinate per input and first-factor pair.
Taking the square root preserves every first-factor test norm. -/
def compress (T : Matrix (V × W) U ℝ) : Matrix (V × (V × U)) U ℝ :=
  Matrix.of fun i u => root (gram_psd (arrange T)) i.2 (i.1,u)

lemma arrange_compress (T : Matrix (V × W) U ℝ) :
    arrange (compress T) = root (gram_psd (arrange T)) := by ext i j; rfl

lemma compress_test (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) :
    vnorm (test (compress T) x z)^2 = vnorm (test T x z)^2 := by
  rw [← arrange_act,← arrange_act,arrange_compress,vnorm_sq,← quad_gram,
    root_gram,quad_gram,vnorm_sq]

lemma compress_small {T : Matrix (V × W) U ℝ} (h : Small T) : Small (compress T) := by
  intro v
  refine le_trans ?_ (h v)
  rw [← vnorm_sq,← vnorm_sq,← test_size,← test_size]
  exact le_of_eq (sum_congr rfl fun _ _ => compress_test _ _ _)

lemma test_bdd {T : Matrix (V × W) U ℝ} (ht : Small T) {x : U → ℝ} {z : V → ℝ}
    (hx : vnorm x ≤ 1) (hz : vnorm z ≤ 1) : vnorm (test T x z) ≤ 1 := by
  refine le_of_sq_le_sq ((Cut.hs_action (block T x)ᵀ hz).trans ?_) zero_le_one
  rw [hs2_transpose,Cut.block,asMat_cost,← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nn _) ((vnorm_small ht _).trans hx) _

lemma achieve (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) :
    ∃ w : W → ℝ, vnorm w ≤ 1 ∧ x ⬝ᵥ Tᵀ *ᵥ prodVec z w = vnorm (test T x z) := by
  let u := test T x z
  by_cases hu : vnorm u = 0
  · refine ⟨0,by simp,?_⟩
    rw [mv_dot,transpose_transpose,← test_pair]
    change u ⬝ᵥ 0 = vnorm u
    rw [hu,dotProduct_zero]
  have hp : 0 < vnorm u := (vnorm_nn _).lt_of_ne (Ne.symm hu)
  refine ⟨(vnorm u)⁻¹ • u,?_,?_⟩
  · rw [vnorm_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hu]
  rw [mv_dot,transpose_transpose,← test_pair]
  change u ⬝ᵥ (vnorm u)⁻¹ • u = vnorm u
  rw [dotProduct_smul,smul_eq_mul,← vnorm_sq,sq,inv_mul_cancel_left₀ hu]

end LogRank.TangentArity.Prune

