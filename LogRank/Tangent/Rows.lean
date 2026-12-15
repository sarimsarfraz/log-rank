module
public import LogRank.Tangent.Cardinality

/-! Unit labels, their tangent spaces, and rank loss at a fixed anchor. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι]


structure Rows (X ι : Type) [Fintype ι] where
  x : X → ι → ℝ
  unit : ∀ i, x i ⬝ᵥ x i = 1

namespace Rows
variable (R : Rows X ι)

def cloud : Cloud X where
  K := gram R.x
  psd := psd_gram _
  unit := R.unit

def transverse (z i : X) : ι → ℝ := R.x i - (R.x i ⬝ᵥ R.x z) • R.x z

omit [Fintype X] in
lemma orth (z i : X) : R.transverse z i ⬝ᵥ R.x z = 0 := by
  rw [transverse,sub_dotProduct,smul_dotProduct,smul_eq_mul,R.unit,mul_one,sub_self]

omit [Fintype X] in
lemma residual (z : X) : R.cloud.perp z = gram (R.transverse z) := by
  ext i j
  rw [Cloud.perp,Matrix.sub_apply,Cloud.axis,projector,vecMulVec_apply,col_apply,col_apply,
    gram_apply,transverse.eq_def R z j,dotProduct_sub,dotProduct_smul,R.orth]
  change R.x i ⬝ᵥ R.x j - (R.x i ⬝ᵥ R.x z)*(R.x j ⬝ᵥ R.x z) = _
  rw [transverse,sub_dotProduct,smul_dotProduct,dotProduct_comm (R.x z) (R.x j)]
  simp

omit [Fintype X] in
lemma perp_psd (z : X) : (R.cloud.perp z).PosSemidef := by
  rw [R.residual]
  exact psd_gram _

lemma perp_rank (z : X) : (R.cloud.perp z).rank ≤ Fintype.card ι - 1 := by
  let A : Matrix X ι ℝ := Matrix.of (R.transverse z)
  have hx : R.x z ∈ A.mulVecLin.ker := LinearMap.mem_ker.mpr (funext (R.orth z))
  have hn : R.x z ≠ 0 := by
    intro he
    have := R.unit z
    rw [he,zero_dotProduct] at this
    exact zero_ne_one this
  have : Nontrivial A.mulVecLin.ker :=
    ⟨⟨⟨R.x z,hx⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  have ht := Module.finrank_pos (R := ℝ) (M := A.mulVecLin.ker)
  rw [R.residual]
  change (A*Aᵀ).rank ≤ _
  apply (rank_mul_le_left _ _).trans
  rw [Matrix.rank]
  omega

omit [Fintype X] in
lemma distinct (h : ∀ i j, i ≠ j → R.x i ≠ R.x j ∧ R.x i ≠ -R.x j) :
    R.cloud.Distinct := by
  intro i j hij
  have hu : 0 < (R.transverse j i) ⬝ᵥ (R.transverse j i) := by
    refine (dot_nn _).lt_of_ne fun hz => ?_
    have he := sub_eq_zero.mp (dot_eq_zero.mp hz.symm)
    have t := R.unit i
    change R.x i = (R.x i ⬝ᵥ R.x j) • R.x j at he
    generalize R.x i ⬝ᵥ R.x j = a at he
    rw [he,dot_scale,R.unit,mul_one] at t
    rcases sq_eq_one_iff.mp t with ht|ht
    · exact (h i j hij).1 (by simpa [ht] using he)
    exact (h i j hij).2 (by simpa [ht] using he)
  have hd := congrFun (congrFun (R.residual j) i) i
  rw [Cloud.perp,Matrix.sub_apply,Cloud.unit,Cloud.axis,projector,vecMulVec_apply,
    col_apply,gram_apply] at hd
  exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩

end Rows

omit [Fintype X] in
lemma exists_orthogonal [DecidableEq ι] (hr : 2 ≤ Fintype.card ι) {x : ι → ℝ}
    (hx : x ⬝ᵥ x = 1) : ∃ u : ι → ℝ, u ⬝ᵥ x = 0 ∧ 0 < u ⬝ᵥ u := by
  by_contra! hh
  have he : (1 : Mat ι) = projector x := by
    ext i j
    let v : ι → ℝ := (1 : Mat ι).col j
    have hv : v ⬝ᵥ x = x j := by
      change ((1 : Mat ι)ᵀ *ᵥ x) j = _
      rw [transpose_one,one_mulVec]
    have h : v - x j • x = 0 := dot_eq_zero.mp <| le_antisymm (hh _ (by
      rw [sub_dotProduct,smul_dotProduct,hv,hx,smul_eq_mul,mul_one,sub_self])) (dot_nn _)
    simpa [v,projector,vecMulVec_apply,col_apply,mul_comm] using congrFun (sub_eq_zero.mp h) i
  have ht := rank_vecMulVec_le x x
  change (projector x).rank ≤ 1 at ht
  rw [← he,rank_one] at ht
  omega

end LogRank.Tangent
