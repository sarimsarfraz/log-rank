module
public import LogRank.SimpleDegree.Cover
public import LogRank.ClassicalDegree.FormsSpec
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Block embeddings preserving the natural twisted pairing

On two equal blocks the action is A on the first and the inverse
transpose of σ(A) on the second. Any additional block is fixed.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]

open Matrix

/-- Block diagonal concatenation in the determinant-one groups. -/
def block (A : SpecialLinearGroup n F) (B : SpecialLinearGroup t F) :
    SpecialLinearGroup (n ⊕ t) F :=
  ⟨fromBlocks A.val 0 0 B.val, by rw [det_fromBlocks_zero₂₁,A.property,B.property,mul_one]⟩

lemma block_one :
    block (1 : SpecialLinearGroup n F) (1 : SpecialLinearGroup t F) = 1 :=
  Subtype.ext fromBlocks_one

lemma block_mul (A A' : SpecialLinearGroup n F) (B B' : SpecialLinearGroup t F) :
    block (A*A') (B*B') = block A B * block A' B' := by
  apply Subtype.ext
  change fromBlocks (A.val * A'.val) 0 0 (B.val * B'.val) =
    fromBlocks A.val 0 0 B.val * fromBlocks A'.val 0 0 B'.val
  simp [fromBlocks_multiply]

lemma block_first {A A' : SpecialLinearGroup n F} {B B' : SpecialLinearGroup t F}
    (h : block A B = block A' B') : A = A' := by
  apply SpecialLinearGroup.ext
  exact fun i j => congrArg
    (fun M : SpecialLinearGroup (n ⊕ t) F => M (Sum.inl i) (Sum.inl j)) h

lemma block_smul (A : SpecialLinearGroup n F) (B : SpecialLinearGroup t F)
    (x : n ⊕ t → F) :
    block A B • x = Sum.elim (A • (x ∘ Sum.inl)) (B • (x ∘ Sum.inr)) := by
  change fromBlocks A.val 0 0 B.val *ᵥ x = _
  rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
  rfl

/-- Twisted contragredient. -/
def dual (σ : F →+* F) : SpecialLinearGroup n F →* SpecialLinearGroup n F where
  toFun A := SpecialLinearGroup.transpose ((SpecialLinearGroup.map σ A)⁻¹)
  map_one' := by
    rw [map_one,inv_one]
    exact Subtype.ext Matrix.transpose_one
  map_mul' A B := by
    rw [map_mul,_root_.mul_inv_rev]
    exact Subtype.ext (Matrix.transpose_mul _ _)

lemma pair_dual (σ : F →+* F) (A : SpecialLinearGroup n F) (x y : n → F) :
    pair σ (A • x) (dual σ A • y) = pair σ x y := by
  let B := SpecialLinearGroup.map σ A
  have h : σ ∘ (A • x) = B • (σ ∘ x) := funext (σ.map_mulVec A.val x)
  rw [pair,h]
  change (B.val *ᵥ (σ ∘ x)) ⬝ᵥ (B⁻¹).valᵀ *ᵥ y = _
  rw [dotProduct_transpose_mulVec,mulVec_mulVec,
    show (B⁻¹).val * B.val = 1 from congrArg Subtype.val (inv_mul_cancel B),
    one_mulVec,dotProduct_comm]
  rfl

def embed (σ : F →+* F) : SpecialLinearGroup n F →* SpecialLinearGroup (Index n t) F where
  toFun A := block (block A (dual σ A)) 1
  map_one' := by rw [map_one,block_one,block_one]
  map_mul' A B := by
    rw [map_mul,block_mul]
    exact (congrArg (block _) (one_mul _)).symm.trans (block_mul _ _ _ _)

lemma embed_injective (σ : F →+* F) : Function.Injective (embed (n := n) (t := t) σ) :=
  fun _ _ he => block_first (block_first he)

end LogRank.ClassicalDegree
