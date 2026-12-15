module
public import LogRank.TangentOptimize.Linear

/-! The difference between applying the derivative before and after the adjoint. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable (W : Matrix (X × U) X ℝ)

def defect (J : X → Matrix Y V ℝ) (h : X → Y → ℝ) :=
  action W (fun x => (J x)ᵀ *ᵥ h x) - move (fun x => (J x)ᵀ) (action W h)

omit [Fintype U] [Fintype V] in
lemma defect_fixed (F : Matrix Y V ℝ) (h : X → Y → ℝ) :
    defect W (fun _ => F) h = 0 := by rw [defect,action_linear,sub_self]

omit [Fintype U] [Fintype V] in
lemma defect_add (A B : X → Matrix Y V ℝ) (h : X → Y → ℝ) :
    defect W (A+B) h = defect W A h + defect W B h := by
  have he : (fun x => ((A+B) x)ᵀ *ᵥ h x) =
      (fun x => (A x)ᵀ *ᵥ h x) + fun x => (B x)ᵀ *ᵥ h x := by
    ext x
    simp only [Pi.add_apply,transpose_add,add_mulVec]
  have hf : (fun x => ((A+B) x)ᵀ) = (fun x => (A x)ᵀ) + fun x => (B x)ᵀ := by
    ext
    rfl
  rw [defect,he,hf,action_add,move_plus,defect,defect]
  abel

omit [Fintype U] [Fintype V] in
lemma defect_smul (A : X → Matrix Y V ℝ) (h : X → Y → ℝ) (c : ℝ) :
    defect W (c • A) h = c • defect W A h := by
  have he : (fun x => ((c • A) x)ᵀ *ᵥ h x) = c • fun x => (A x)ᵀ *ᵥ h x := by
    ext x
    simp only [Pi.smul_apply,transpose_smul,smul_mulVec]
  have hf : (fun x => ((c • A) x)ᵀ) = c • fun x => (A x)ᵀ := by
    ext
    rfl
  rw [defect,he,hf,action_smul,move_smul,defect,smul_sub]

def frozen (D : Matrix Y (Z × V) ℝ) (a : X → Z → ℝ) (x : X) :=
  ScaleModel.slice D (a x)

omit [Fintype U] [Fintype X] [Fintype Y] in
lemma frozen_apply (D : Matrix Y (Z × V) ℝ) (a : X → Z → ℝ) (z : X → U × V → ℝ) :
    move (frozen D a) z = liftField D (fun t i => a t i.2.1 * z t (i.1,i.2.2)) := by
  ext x i
  change (ScaleModel.slice D (a x) *ᵥ (fun j => z x (i.1,j))) i.2 = _
  rw [slice_apply]
  rfl

lemma defect_frozen (D : Matrix Y (Z × V) ℝ) (a : X → Z → ℝ) (h : X → Y → ℝ)
    (z : X → U × V → ℝ) :
    pair μ z (defect W (frozen D a) h) = dualGap μ W D a h z := by
  rw [defect,pair_sub,pair_adjoint,frozen_apply]
  simp only [pair,dualGap,funext (adjoint_formula D a h),frozen]

omit [Fintype X] [Fintype Y] in
lemma jac_decompose (F : Matrix Y V ℝ) (Q : Matrix Y (V × V) ℝ)
    (x : X → V → ℝ) {H : ℝ} (hh : 0 < H) :
    (fun t => jac Q F (x t)) = (fun _ => F) +
      H • frozen Q (normalized H x) + H • frozen (reverseInputs Q) (normalized H x) := by
  have he (A : Matrix Y (V × V) ℝ) (t : X) :
      H • frozen A (normalized H x) t = ScaleModel.slice A (x t) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [smul_mulVec,frozen,slice_apply,slice_apply,← Matrix.mulVec_smul]
    congr 1
    ext i
    change H * (normalized H x t i.1 * _) = x t i.1 * _
    rw [← mul_assoc]
    exact congrArg (fun v => v i.1 * _) (normalized_apply hh x t)
  funext t
  simp only [Pi.add_apply,Pi.smul_apply,he,jac]

omit [Fintype U] in
lemma defect_jac (F : Matrix Y V ℝ) (Q : Matrix Y (V × V) ℝ)
    (x : X → V → ℝ) {H : ℝ} (hh : 0 < H) (h : X → Y → ℝ) :
    defect W (fun t => jac Q F (x t)) h =
      H • defect W (frozen Q (normalized H x)) h +
      H • defect W (frozen (reverseInputs Q) (normalized H x)) h := by
  rw [jac_decompose F Q x hh,defect_add,defect_add,defect_fixed,
    zero_add,defect_smul,defect_smul]

end LogRank.TangentOptimize
