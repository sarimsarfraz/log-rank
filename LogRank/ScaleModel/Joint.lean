module
public import LogRank.ScaleModel.Channel

/-! Tensoring heterogeneous output channels in the order required by extraction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
namespace Channel
variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] {p : ℕ}

def interleave (T : I → Channel Z p) :
    ((∀ i, (T i).H) × (∀ i, (T i).Low)) ≃ (∀ i, (T i).Low × (T i).H) where
  toFun := fun z i => (z.2 i,z.1 i)
  invFun := fun z => (fun i => (z i).2,fun i => (z i).1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def joint (T : I → Channel Z p) :
    Matrix (I → Z) ((∀ i, (T i).H) × (∀ i, (T i).Low)) ℝ :=
  tensorMap (fun i => (T i).matrix) * push (interleave T)

lemma joint_op {T : I → Channel Z p} {R : ℝ}
    (h : ∀ i, Op (T i).matrix R) : Op (joint T) (R^Fintype.card I) := by
  refine (Op.product (a := fun _ => R) h).on_right (Op.push (interleave T).injective) |>.mono ?_
  rw [prod_const,card_univ]

omit [Fintype Z] in
lemma joint_apply (T : I → Channel Z p)
    (w : ∀ i, (T i).H → ℝ) (u : ∀ i, (T i).Low → ℝ) :
    joint T *ᵥ prodVec (product w) (product u) =
      product (fun i => slice (T i).matrix (u i) *ᵥ w i) := by
  simp only [joint,← mulVec_mulVec,slice_apply]
  rw [← tensorMap_apply]
  congr 1
  funext x
  rw [push_apply]
  change (∏ i, w i (x i).2) * (∏ i, u i (x i).1) = ∏ i, u i (x i).1 * w i (x i).2
  rw [prod_mul_distrib,mul_comm]

omit [Fintype Z] in
lemma joint_applyC (T : I → Channel Z p)
    (w : ∀ i, (T i).H → ℂ) (u : ∀ i, (T i).Low → ℂ) :
    opC (joint T) (pair (product w) (product u)) =
      product (fun i => (T i).output (u i) (w i)) := by
  simp only [joint,opC_mul,output,cslice_apply]
  simp only [opC,← ctensor_real]
  rw [← ctensor_apply]
  congr 1
  funext x
  change opC (push (interleave T)) _ _ = _
  rw [opC_push]
  change (∏ i, w i (x i).2) * (∏ i, u i (x i).1) = ∏ i, u i (x i).1 * w i (x i).2
  rw [prod_mul_distrib,mul_comm]

def mixedOutputs (T : I → Channel Z p) (u : ∀ i, (T i).Low → ℂ)
    (w v : ∀ i, (T i).H → ℂ) (j : I) : (I → Z) → ℂ :=
  product (fun i => (T i).output (u i) (if i=j then w i else v i))

lemma mixedOutputs_pin (T : I → Channel Z p) (u : ∀ i, (T i).Low → ℂ)
    (w v : ∀ i, (T i).H → ℂ) (j : I) :
    mixedOutputs T u w v j =
      pin (fun i => (T i).output (u i) (v i)) j *ᵥ (T j).output (u j) (w j) := by
  let g := fun i => (T i).output (u i) (if i=j then w i else v i)
  have he (i : I) (hi : i ≠ j) : (T i).output (u i) (v i) = g i := by simp [g,hi]
  simpa only [mixedOutputs,g,ite_true] using (pin_of_eq j he).symm

end Channel
end LogRank.ScaleModel
