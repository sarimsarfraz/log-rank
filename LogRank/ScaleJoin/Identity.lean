module

public import LogRank.ScaleJoin.Pull

/-!
# Tensoring a gauge with the identity
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {V U H : Type} [Fintype V] [Fintype H] [Fintype U]
  {M : Gauge U} {R b : ℝ}

/-- Only the low coordinates are observed. -/
def highId (H : Type) [Fintype H] (M : Gauge U) : Gauge (H × U) where
  J := M.J
  E j := H × M.E j
  B j := (1 : Mat H) ⊗ₖ M.B j

lemma row_sq (x : H × U → ℝ) :
    vnorm x ^ 2 = ∑ i, vnorm (fun j => x (i,j)) ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_prod_type]

omit [Fintype V] in
lemma row_identity (B : Matrix V U ℝ) (x : H × U → ℝ) (i : H) :
    (fun j => ((1 : Mat H) ⊗ₖ B *ᵥ x) (i,j)) = B *ᵥ fun j => x (i,j) := by
  funext j
  simp [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

lemma bound_id (H : Type) [Fintype H] {B : Matrix V U ℝ} (hr : 0 ≤ R)
    (h : Bound B R) : Bound ((1 : Mat H) ⊗ₖ B) R := by
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hr (vnorm_nn _))
  rw [row_sq,mul_pow,row_sq x,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [row_identity,← mul_pow]
  exact pow_le_pow_left₀ (vnorm_nn _) (h _) _

lemma cost_id (H : Type) [Fintype H] (hr : 0 ≤ R)
    (h : M.cost R b) : (highId H M).cost R b :=
  ⟨h.1,fun (j : M.J) => bound_id H hr (h.2 j)⟩

lemma adm_id {w : H → ℝ} {t : U → ℝ}
    (hw : vnorm w ≤ 1) (ht : M.adm t) : (highId H M).adm (prodVec w t) := by
  refine ⟨by rw [vnorm_prod]; exact (mul_le_of_le_one_right (vnorm_nn _) ht.1).trans hw,?_⟩
  intro (j : M.J)
  change vnorm (((1 : Mat H) ⊗ₖ M.B j) *ᵥ prodVec w t) ≤ 1
  rw [← cnorm_lift,← opC_lift,lift_pair,opC_kron,opC_one,opC_lift,cnorm_pair,
    cnorm_lift,cnorm_lift]
  exact (mul_le_of_le_one_right (vnorm_nn _) (ht.2 j)).trans hw

lemma admC_id {w : H → ℂ} {t : U → ℂ}
    (h : (highId H M).admC (productPair w t)) : M.admC ((cnorm w : ℂ) • t) := by
  refine ⟨?_,?_⟩
  · rw [cnorm_real_smul,abs_of_nonneg (cnorm_nn _),← cnorm_pair]
    exact h.1
  intro j
  have hj : cnorm (opC ((1 : Mat H) ⊗ₖ M.B j) (pair w t)) ≤ 1 := h.2 j
  rw [opC_kron,opC_one,cnorm_pair] at hj
  rw [mulVec_smul,cnorm_real_smul,abs_of_nonneg (cnorm_nn _)]
  exact hj

end LogRank.ScaleJoin
