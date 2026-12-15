module
public import LogRank.ClassicalDegree.Blocks

/-!
# Determinant-one groups of hyperbolic forms

The quadratic case preserves x · y + q(z), including in characteristic
two. The unitary case preserves c σ(x) · y' + σ(c σ(x') · y) + h(z,z').
For an involution σ and a Hermitian tail this is a Hermitian form.
The proof imposes no restriction on the tail function itself.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]

open Matrix

variable (σ : F →+* F) (A : SpecialLinearGroup n F) (x : Index n t → F)

lemma left_embed : left (embed (t := t) σ A • x) = A • left x := by
  change left (block (block A (dual σ A)) (1 : SpecialLinearGroup t F) • x) = _
  rw [block_smul,block_smul]
  rfl

lemma right_embed : right (embed (t := t) σ A • x) = dual σ A • right x := by
  change right (block (block A (dual σ A)) (1 : SpecialLinearGroup t F) • x) = _
  rw [block_smul,block_smul]
  rfl

lemma tail_embed : tail (embed (t := t) σ A • x) = tail x := by
  change tail (block (block A (dual σ A)) (1 : SpecialLinearGroup t F) • x) = _
  rw [block_smul,one_smul]
  rfl

lemma cross_embed (y : Index n t → F) :
    pair σ (left (embed (t := t) σ A • x)) (right (embed (t := t) σ A • y)) =
    pair σ (left x) (right y) := by
  rw [left_embed,right_embed,pair_dual]

lemma orthogonal_embed (q : (t → F) → F) :
    embed (RingHom.id F) A ∈ orthogonal n q := by
  intro x _
  change quadratic q (embed (t := t) (RingHom.id F) A • x) = quadratic q x
  unfold quadratic
  rw [tail_embed]
  exact congrArg (· + q (tail x)) (cross_embed (RingHom.id F) A x x)

lemma unitary_embed (c : F) (h : (t → F) → (t → F) → F) :
    embed σ A ∈ unitary n σ c h := by
  intro x y
  unfold hermitian
  rw [cross_embed,cross_embed,tail_embed,tail_embed]

end LogRank.ClassicalDegree
