module
public import LogRank.TangentOptimize.Program

/-! The Jacobian of a quadratic and linear map, evaluated using a single program vector. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def polynomial (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ) (x : V → ℝ) : Y → ℝ :=
  Q *ᵥ prodVec x x + F *ᵥ x

def reverseInputs (Q : Matrix Y (V × V) ℝ) := Q * push (Equiv.prodComm V V)

def jac (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ) (x : V → ℝ) :=
  F + ScaleModel.slice Q x + ScaleModel.slice (reverseInputs Q) x

variable {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {L : ℝ}

lemma reverse_op (h : Op Q L) : Op (reverseInputs Q) L :=
  h.on_right (Op.push (Equiv.prodComm V V).injective)

omit [Fintype Y] in
lemma reverse_apply (Q : Matrix Y (V × V) ℝ) (x y : V → ℝ) :
    reverseInputs Q *ᵥ prodVec x y = Q *ᵥ prodVec y x := by
  rw [reverseInputs,← mulVec_mulVec]
  congr 1
  ext i
  rw [push_apply]
  exact mul_comm _ _

omit [Fintype Y] in
lemma jac_apply (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ) (x v : V → ℝ) :
    jac Q F x *ᵥ v = F *ᵥ v + Q *ᵥ prodVec x v + Q *ᵥ prodVec v x := by
  rw [jac,add_mulVec,add_mulVec,slice_apply,slice_apply,reverse_apply]

def jacProgram (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (W : Matrix V S ℝ) (c : S → ℝ) : Matrix Y (V × S) ℝ :=
  F * (appendVec c)ᵀ + (Q + reverseInputs Q) * ((1 : Mat V) ⊗ₖ W)

lemma jacProgram_op {R H : ℝ} (hq : Op Q R) (hf : Op F R)
    {W : Matrix V S ℝ} (hw : Op W (4*H)) {c : S → ℝ} (hc : vnorm c ≤ 4)
    (hr : 100 ≤ R) (hH : H ≤ R) :
    Op (jacProgram Q F W c) (R^3) := by
  have h₁ := hf.comp ((append_op V c).transpose.mono hc)
  have h₂ := (hq.add (reverse_op hq)).comp ((Op.one V).kron hw)
  refine (h₁.add h₂).mono ?_
  nlinarith only [hr,mul_le_mul_of_nonneg_left hH hf.nn,
    mul_le_mul_of_nonneg_right hr (sq_nonneg R)]

omit [Fintype Y] in
lemma jacProgram_apply (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (W : Matrix V S ℝ) {c : S → ℝ} {s : S → ℝ} (hc : c ⬝ᵥ s = 1)
    (v : V → ℝ) :
    jacProgram Q F W c *ᵥ prodVec v s = jac Q F (W *ᵥ s) *ᵥ v := by
  rw [jacProgram,add_mulVec,← mulVec_mulVec,append_dual,hc,one_smul,
    ← mulVec_mulVec,kron_prodVec,one_mulVec,add_mulVec,reverse_apply,jac_apply]
  abel

end LogRank.TangentOptimize
