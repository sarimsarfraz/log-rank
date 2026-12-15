module
public import LogRank.Tangent.Rows

/-! The two-copy tangent estimate for arbitrary real linear tests. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι]


/-- Unnormalized symmetric tangent. Its squared norm at a unit anchor is
twice the squared length on the orthogonal complement. -/
def tangent (x : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] Mat ι where
  toFun u := vecMulVec x u + vecMulVec u x
  map_add' u v := by rw [vecMulVec_add,add_vecMulVec]; abel
  map_smul' r u := by rw [vecMulVec_smul,smul_vecMulVec,smul_add]; rfl

lemma tangent_norm {x u : ι → ℝ} (hx : x ⬝ᵥ x = 1) (hu : u ⬝ᵥ x = 0) :
    hs2 (tangent x u) = 2 * (u ⬝ᵥ u) := by
  change hs2 (vecMulVec x u + vecMulVec u x) = _
  simp only [hs2_trace,transpose_add,transpose_vecMulVec,Matrix.add_mul,Matrix.mul_add,
    vecMulVec_mul_vecMulVec,trace_add,trace_vecMulVec,dotProduct_smul,smul_eq_mul,
    dotProduct_comm x u,hx,hu]
  ring

lemma tangent_quad (x u y : ι → ℝ) :
    quad (tangent x u) y = 2 * (x ⬝ᵥ y) * (u ⬝ᵥ y) := by
  change quad (vecMulVec x u + vecMulVec u x) y = _
  simp only [quad_trace,projector,Matrix.add_mul,trace_add,vecMulVec_mul_vecMulVec,
    trace_vecMulVec,dotProduct_smul,smul_eq_mul]
  ring

omit [Fintype X] in
lemma tangent_trace {x u : ι → ℝ} (hu : u ⬝ᵥ x = 0) :
    (tangent x u).trace = 0 := by
  change (vecMulVec x u + vecMulVec u x).trace = _
  rw [trace_add,trace_vecMulVec,trace_vecMulVec,dotProduct_comm x u,hu,add_zero]

lemma lifts_norm (w : X → ι → ℝ) (v : X → ℝ) :
    hs2 (-(∑ i, v i • projector (w i))) = quad (gram w ⊙ gram w) v := by
  rw [hs2_trace,transpose_neg,neg_mul_neg,quad]
  simp only [transpose_sum,transpose_smul,projector,transpose_vecMulVec,Finset.sum_mul,
    Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,
    trace_sum,trace_smul,trace_vecMulVec,dotProduct_smul,smul_eq_mul]
  change _ = ∑ i, v i * ∑ j, (gram w ⊙ gram w) i j * v j
  simp only [Finset.mul_sum,hadamard_apply,gram_apply,dotProduct_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

namespace Rows
variable (R : Rows X ι)

def response (z : X) (v : X → ℝ) : ι → ℝ :=
  ∑ i, (R.cloud.K i z * v i) • R.transverse z i

lemma response_orth (z : X) (v : X → ℝ) : R.response z v ⬝ᵥ R.x z = 0 := by
  simp only [response,sum_dotProduct,smul_dotProduct,R.orth,smul_zero,sum_const_zero]

lemma response_norm (z : X) (v : X → ℝ) :
    R.response z v ⬝ᵥ R.response z v = quad (R.cloud.axis z ⊙ R.cloud.perp z) v := by
  rw [Cloud.axis,axis_mask,quad_mask,R.residual,quad_gram_vec]
  rfl

omit [Fintype X] in
lemma square_split (z i : X) :
    projector (R.x i) = R.cloud.K i z ^ 2 • projector (R.x z) +
      R.cloud.K i z • tangent (R.x z) (R.transverse z i) + projector (R.transverse z i) := by
  change _ = (R.x i ⬝ᵥ R.x z)^2 • projector (R.x z) +
    (R.x i ⬝ᵥ R.x z) • (vecMulVec (R.x z) (R.transverse z i) +
      vecMulVec (R.transverse z i) (R.x z)) + _
  ext j k
  simp only [projector,vecMulVec_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    transverse,Pi.sub_apply,Pi.smul_apply]
  ring

variable {U : Type} [AddCommGroup U] [Module ℝ U] (T : Mat ι →ₗ[ℝ] U)

/-- Test only the two-copy relation, before any higher powers are formed. -/
lemma cancel (h : ∀ i, T (projector (R.x i)) = 0) (z : X) (v : X → ℝ) :
    T (tangent (R.x z) (R.response z v)) =
      T (-(∑ i, v i • projector (R.transverse z i))) := by
  simp only [response,map_sum,map_smul,map_neg,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := h i
  rw [R.square_split z i,map_add,map_add,map_smul,map_smul,h,smul_zero,zero_add] at hi
  rw [mul_comm,mul_smul,eq_neg_of_add_eq_zero_left hi,smul_neg]

theorem test {L : ℝ} (hL : 0 < L) (q : U → ℝ)
    (hu : ∀ F, q (T F) ≤ L * hs2 F)
    (h : ∀ i, T (projector (R.x i)) = 0)
    (z : X) (ht : ∀ u, u ⬝ᵥ R.x z = 0 → 4 * (u ⬝ᵥ u) ≤ q (T (tangent (R.x z) u)))
    (v : X → ℝ) :
    (4/L) * quad (R.cloud.axis z ⊙ R.cloud.perp z) v ≤
      quad (R.cloud.perp z ⊙ R.cloud.perp z) v := by
  have hb := ht _ (R.response_orth z v)
  rw [R.cancel T h,R.response_norm] at hb
  have hh := hb.trans (hu _)
  rw [lifts_norm,← R.residual] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hL,mul_comm _ L]
  exact hh

theorem growth {L : ℝ} (hL : 0 < L) (q : U → ℝ)
    (hu : ∀ F, q (T F) ≤ L * hs2 F)
    (h : ∀ i, T (projector (R.x i)) = 0)
    (ht : ∀ z u, u ⬝ᵥ R.x z = 0 → 4 * (u ⬝ᵥ u) ≤ q (T (tangent (R.x z) u))) :
    R.cloud.Growth (Fintype.card ι - 1) (4/L) :=
  ⟨R.perp_psd,R.perp_rank,fun z v => by rw [quad_smul]; exact R.test T hL q hu h z (ht z) v⟩

end Rows
end LogRank.Tangent
