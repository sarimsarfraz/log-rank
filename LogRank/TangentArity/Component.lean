module
public import LogRank.TangentArity.Budget

/-! Real components of the right boundary, indexed by a likelihood level. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {A X I : Type} [Fintype A] [DecidableEq A] [Fintype X] [Fintype I]
  [DecidableEq I] {μ : Law X} {u : Signal μ I} {m p : ℕ} {U P S : ℝ}
  {l : Outcome U} {F : Matrix (A → I) I ℝ} {M : Mat I}

def cutMatrix (F : Matrix (A → I) I ℝ) (s : Finset A) := push (cutWords I s) * F

def component (u : Signal μ I) (m : ℕ) (l : Outcome U) (x : X) (M : Mat I) :=
  response (push (pack I (Fin m)) * level (u.prod (u.copies m)).ensemble.state l)
    ((u.copies m).v x) * M

def Fits (F : Matrix (A → I) I ℝ) (S : ℝ) (p : ℕ) (s : Finset A) : Prop :=
  Approximable (cutMatrix F s) (S^(10*s.card)) (1/S^(1000*p)) ∧
    (s.card = 1 → LinearBound (cutMatrix F s))

def Ready (F : Matrix (A → I) I ℝ) (S : ℝ) (p : ℕ) : Prop :=
  Op F (S^p) ∧ ∀ s : Finset A, 1 ≤ s.card → s.card ≤ 2*p → Fits F S p s

omit [DecidableEq I] in
lemma cutMatrix_op (h : Op F P) (s : Finset A) : Op (cutMatrix F s) P :=
  (Op.push (cutWords I s).injective).on_left h

lemma component_op {x : X} (hx : 0 < μ x) (hm : Op M 1) (hl : exp (score l) ≤ P) :
    Op (component u m l x M) P :=
  (response_op ((Op.push (pack I (Fin m)).injective).on_left
    ((level_op _ _).mono hl)) _ (unit (u.copies m) x hx)).on_right hm

lemma component_cutMatrix (s : Finset (Option (Fin m))) (x : X) (M : Mat I) :
    cutMatrix (component u m l x M) s =
      response (restore (Fintype.card I) (program u s l)) ((u.copies m).v x) * M := by
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (dimension u.ensemble.state)
  rw [cutMatrix,component,program,restore_view _ hd,← Matrix.mul_assoc]
  congr 1
  have he : push (splitAtSet I s) = push (cutWords I s) * push (pack I (Fin m)) :=
    (push_mul (pack I (Fin m)) (cutWords I s)).symm
  rw [he,Matrix.mul_assoc]
  ext i j
  simp only [push_mul_apply,response,of_apply]

end LogRank.TangentArity.Cut
