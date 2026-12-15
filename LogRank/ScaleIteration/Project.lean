module

public import LogRank.ScaleModel.Advance
public import LogRank.ScaleTerminal.Polynomial

/-!
# Testing selected output components of a common affine word
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {X W I J : Type} [Fintype X] [Fintype W] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {F : Collection X} {p : ℕ}

omit [Fintype X] [Fintype W] in
lemma polyMap_pick (l : F.L) (f : F.Z → MvPolynomial W ℝ) (z : F.U l) :
    polyMap (pick F.U l) f z = f ⟨l,z⟩ := by
  simp [polyMap,pick,push]

/-- Read the specified output component independently in each slot. -/
def readout (a : I → F.L) : Matrix (∀ i, F.U (a i)) (I → F.Z) ℝ :=
  tensorMap (fun i => pick F.U (a i))

omit [Fintype X] in
lemma readout_small (a : I → F.L) : Small (readout a) := by
  have h := Op.product (A := fun i => pick F.U (a i)) (a := fun _ => 1)
    (fun i => pick_op F.U (a i))
  rw [prod_const_one] at h
  exact h.small

def projected (a : I → F.L) (b : J → F.L) (A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ) :
    Matrix (J → F.Z) (I → F.Z) ℝ := (readout b)ᵀ * A * readout a

omit [Fintype X] in
lemma projected_small (a : I → F.L) (b : J → F.L)
    {A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ} (h : Small A) :
    Small (projected a b A) :=
  ((readout_small b).transpose.comp h).comp (readout_small a)

omit [Fintype X] in
lemma projected_flip (a : I → F.L) (b : J → F.L)
    (A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ) :
    (projected a b A)ᵀ = projected b a Aᵀ := by
  rw [projected,projected,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

lemma actual_projected (μ : Law X) (a : I → F.L) (b : J → F.L)
    (A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ)
    (f : I → X → F.Z → ℝ) (g : J → X → F.Z → ℝ) :
    actualTest μ (projected a b A) f g =
      actualTest μ A (fun i x z => f i x ⟨a i,z⟩) (fun j x z => g j x ⟨b j,z⟩) := by
  simp only [actualTest,projected,← mulVec_mulVec,mv_dot (readout b)ᵀ,
    transpose_transpose]
  simp only [readout,tensorMap_apply]
  have he (l : F.L) (v : F.Z → ℝ) : pick F.U l *ᵥ v = fun z => v ⟨l,z⟩ :=
    funext (pick_apply l v)
  simp only [he]

omit [Fintype X] in
lemma formal_projected (a : I → F.L) (b : J → F.L)
    (A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ)
    (f : I → F.Z → MvPolynomial W ℝ) (g : J → F.Z → MvPolynomial W ℝ) :
    formalTest (projected a b A) f g =
      formalTest A (fun i z => f i ⟨a i,z⟩) (fun j z => g j ⟨b j,z⟩) := by
  change ScaleTerminal.pair (projected a b A) (product f) (product g) = _
  rw [projected,← pair_left,← pair_right,readout,readout,polyMap_tensor,polyMap_tensor]
  have he (l : F.L) (v : F.Z → MvPolynomial W ℝ) :
      polyMap (pick F.U l) v = fun z => v ⟨l,z⟩ := funext (polyMap_pick l v)
  simp only [he]
  rfl

end LogRank.ScaleIteration
