module
public import LogRank.ScaleTerminal.Error

/-! Retained positions are represented without error, including zero components
of the retained stack. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {X : Type} [Fintype X] (F : Collection X) (B : Pool X)
  (μ : Law X) (b : Pass) (i : F.L)

def lowLabel (h : F.level i ≤ b.mid) : (smaller F B μ b).L := .inl ⟨i,h⟩

def retainedPiece : Piece (smaller F B μ b) (F.U i) :=
  if h : F.level i ≤ b.mid then
    (Piece.leaf (smaller F B μ b) (lowLabel F B μ b i h)).post
      (b.W⁻¹ • (1 : Mat (F.U i)))
  else Piece.fixed _ 0

lemma retained_size : (retainedPiece F B μ b i).size ≤ F.weight i := by
  rw [retainedPiece]
  split
  · rename_i h
    exact (Piece.size_leaf (lowLabel F B μ b i h)).le
  · rw [Piece.size_fixed]
    exact Nat.zero_le _

lemma retained_op : Op (retainedPiece F B μ b i).A b.raw := by
  let R := fun p : Piece (smaller F B μ b) (F.U i) => Op p.A b.raw
  change R (retainedPiece F B μ b i)
  unfold retainedPiece
  split
  · unfold R
    have hw := Numeric.width b
    have hi := ((Op.one (F.U i)).scale (show 0 ≤ b.W⁻¹ by positivity)).mono
      ((mul_one _).le.trans ((inv_le_one_of_one_le₀ hw).trans (Numeric.raw b)))
    exact Piece.op_post (Piece.op_leaf _) hi
  · unfold R
    exact (Piece.op_fixed (by simp)).mono (Numeric.raw b)

def retainedExpansion : Expansion (smaller F B μ b) (F.U i) :=
  ⟨Unit,inferInstance,fun _ => retainedPiece F B μ b i⟩

lemma retained_valid :
    (retainedExpansion F B μ b i).Valid (F.weight i) b.count b.raw := by
  refine ⟨?_,fun _ => retained_size _ _ _ _ _,fun _ => retained_op _ _ _ _ _⟩
  change (Fintype.card Unit:ℝ) ≤ b.count
  simpa using Numeric.count b

lemma retained_eval (x : X) :
    (retainedExpansion F B μ b i).eval x =
      component (F := F) i *ᵥ F.retained b.mid b.W x := by
  change (∑ _ : Unit, (retainedPiece F B μ b i).eval x) = _
  rw [Fintype.sum_unique, retainedPiece]
  split
  · rename_i h
    erw [Piece.eval_post,Piece.eval_leaf,smul_mulVec,one_mulVec,kept i h]
    rfl
  · rename_i h
    rw [Piece.eval_fixed,dropped i (lt_of_not_ge h)]

end LogRank.ScaleTerminal
