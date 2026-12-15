module
public import LogRank.PPTBlock.Spec
public import LogRank.PPTReflection.Channel

/-! Strict positivity under a family with jointly spanning ranges. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {I K L : Type} [Fintype I] [Fintype K] [Fintype L]

def imageState [DecidableEq K] (G : State K) (D : I → Matrix L K ℂ)
    (h : ∑ i, (D i)ᴴ * D i = 1) : State L where
  A := ∑ i, D i * G.A * (D i)ᴴ
  psd := posSemidef_sum _ fun _ _ => G.psd.mul_mul_conjTranspose_same _
  tr := by
    rw [trace_sum]
    have he (i : I) : (D i * G.A * (D i)ᴴ).trace = ((D i)ᴴ * D i * G.A).trace := by
      rw [trace_mul_cycle]
    simp_rw [he]
    rw [← trace_sum,← Matrix.sum_mul,h,Matrix.one_mul,G.tr]

lemma image_pos {A : Mat K} (hA : A.PosDef) (D : I → Matrix L K ℂ)
    (hD : (∑ i, D i * (D i)ᴴ).PosDef) : (∑ i, D i * A * (D i)ᴴ).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(posSemidef_sum _ fun i _ => hA.posSemidef.mul_mul_conjTranspose_same (D i)).isHermitian,?_⟩
  intro v hv
  have he : ∃ i, (D i)ᴴ *ᵥ v ≠ 0 := by
    by_contra! h
    apply hv
    apply hD.mulVec_injective
    simp only [sum_mulVec,← mulVec_mulVec,h,mulVec_zero,Finset.sum_const_zero]
  rw [sum_mulVec,dotProduct_sum]
  apply sum_pos' (fun i _ => (hA.posSemidef.mul_mul_conjTranspose_same (D i)).dotProduct_mulVec_nonneg _)
  obtain ⟨i,hi⟩ := he
  refine ⟨i,mem_univ _,?_⟩
  simpa only [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,
    Matrix.mul_assoc] using hA.dotProduct_mulVec_pos hi
end LogRank.PPT.Block
