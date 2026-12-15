module
public import LogRank.PPTBi.Main
public import LogRank.PPTMessage.Effect

/-! Uncentering a self-adjoint contraction gives a binary effect, in both directions. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

variable [DecidableEq X]

omit [DecidableEq X] in
lemma norm_dot (v : X → ℂ) : star v ⬝ᵥ v = (∑ i, ‖v i‖^2 : ℝ) := by
  simp only [dotProduct,Pi.star_apply,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,
    Complex.star_def,mul_comm]

lemma gram {T : Mat X} (h : Contraction T) : (1 - Tᴴ*T).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_one.sub (isHermitian_conjTranspose_mul_self _),fun v => ?_⟩
  rw [sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,dotProduct_mulVec,
    ← star_mulVec,norm_dot,norm_dot,← Complex.ofReal_sub]
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h v),rfl⟩

def center (M : Mat X) := M + M - 1

lemma effect_center {M : Mat X} (hm : M.PosSemidef) (hc : (1-M).PosSemidef) :
    Contraction (center M) := by
  apply contraction_of_gram
  have h := (hm.conjTranspose_mul_mul_same (1-M)).add (hc.conjTranspose_mul_mul_same M)
  have he : 1 - (center M)ᴴ * center M = (4:ℝ) •
      ((1-M)ᴴ * M * (1-M) + Mᴴ * (1-M) * M) := by
    rw [show (4:ℝ) = 1+1+(1+1) by norm_num]
    simp only [center,add_smul,one_smul,conjTranspose_sub,conjTranspose_add,conjTranspose_one,
      hm.isHermitian.eq,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
    abel
  rw [he]
  exact h.smul (by norm_num)

lemma effect_uncenter {M : Mat X} (hm : (center M).IsHermitian)
    (hc : Contraction (center M)) : M.PosSemidef := by
  have h := (posSemidef_conjTranspose_mul_self (1 + center M)).add (gram hc)
  have he : (1 + center M)ᴴ * (1 + center M) + (1 - (center M)ᴴ * center M) = (4:ℝ) • M := by
    rw [conjTranspose_add,conjTranspose_one,hm.eq,show (4:ℝ) = 1+1+(1+1) by norm_num]
    simp only [add_smul,one_smul,Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one]
    unfold center
    abel
  rw [he] at h
  have h' := h.smul (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [smul_smul,show (1/4:ℝ)*4 = 1 by norm_num,one_smul] at h'
  exact h'

end LogRank.PPT.Bi
