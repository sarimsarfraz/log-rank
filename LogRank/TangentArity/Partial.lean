module
public import LogRank.TangentArity.Front
public import LogRank.PowersBlocks.Lift

/-! First-index partial trace and compressions on its complement. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X V I W Y : Type} [Fintype X] [Fintype V] [Fintype I] [Fintype W] [Fintype Y]
  [DecidableEq I] {μ : Law X} {P c r : ℝ} {a : Signal μ V}
  {T : Matrix ((I × W) × Y) V ℝ}

omit [Fintype I] [Fintype W] in
lemma lift_eq (H : Mat W) : (1 : Mat I) ⊗ₖ H = embedMat H := by
  ext i j
  simp [Matrix.one_apply,embedMat,ite_mul]

lemma ptr_dom {A B : Mat (I × W)} (h : Dom A B) : Dom (ptr A) (ptr B) := by
  intro x
  rw [quad_ptr,quad_ptr]
  exact sum_le_sum fun i _ => h _

omit [DecidableEq I] [Fintype W] in
lemma ptr_scale (F : Mat (I × W)) (a : ℝ) : ptr (a • F) = a • ptr F := by
  ext i j
  simp [ptr,Finset.mul_sum]

lemma ptr_project (H : Mat W) (w : W → ℝ) :
    quad (ptr (front a (project ((1:Mat I) ⊗ₖ H) T))) w =
      quad (ptr (front a T)) (Hᵀ *ᵥ w) := by
  rw [project_front,lift_eq,quad_ptr,quad_ptr]
  refine sum_congr rfl fun i _ => ?_
  rw [← PowersBlocks.Second.embed_apply,embed_transpose]
  exact (by simpa only [transpose_transpose] using
    quad_compress (embedMat H)ᵀ (front a T) (embedVec i w))

lemma ptr_energy (H : Mat W) :
    μ.E (fun x => vnorm (project ((1:Mat I) ⊗ₖ H) T *ᵥ a.v x)^2) =
      (Hᵀ * H * ptr (front a T)).trace := by
  rw [project_energy,← front_image,lift_eq,← embed_transpose,← embed_mul,trace_embed]

variable {Z : Type} [Fintype Z] [DecidableEq Z] {F : Mat Z}

lemma High.fix (h : High F c) (hc : 0 < c) (H : Mat Z)
    (hF : F * H = F) :
    h.Q * H = h.Q := by
  have hh (v : Z → ℝ) : h.Q *ᵥ ((1-H) *ᵥ v) = 0 := by
    have ht := h.lower ((1-H) *ᵥ v)
    have hz : quad F ((1-H) *ᵥ v) = 0 := by
      rw [quad,mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,hF,sub_self,zero_mulVec,dotProduct_zero]
    rw [quad_smul,hz] at ht
    apply dot_eq_zero.mp
    refine le_antisymm ?_ (dot_nn _)
    rw [← quad_gram,h.symm,h.square]
    exact nonpos_of_mul_nonpos_right ht hc
  refine sub_eq_zero.mp ?_
  apply Matrix.mulVec_injective
  ext v i
  have hz := congrFun (hh v) i
  rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,sub_mulVec,Pi.sub_apply,Pi.zero_apply] at hz
  rw [sub_mulVec,Pi.sub_apply,zero_mulVec,Pi.zero_apply]
  linarith

end LogRank.TangentArity.Cut
