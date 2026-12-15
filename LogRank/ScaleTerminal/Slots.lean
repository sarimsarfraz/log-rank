module
public import LogRank.ScaleTerminal.Smaller

/-! In a retained term, every heavy bin position is filled by the projected mean.
All other positions are pulled back through a spectral basis. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {X Z : Type} [Fintype X] {B : Pool X} {F : Collection X} {μ : Law X}
  {b : Pass} {ζ : ℝ}

namespace Pool
variable (B) (F) (μ) (b) (i : B.L)

def slotLabel (j : Fin (b.mid-9)) : (smaller F B μ b).L := .inr (i,j)

def slot : Bin b.mid → Piece (smaller F B μ b) (B.U i)
  | none => Piece.fixed _ (mean μ (B.part μ b i none))
  | some j =>
    (Piece.leaf (smaller F B μ b) (B.slotLabel F μ b i j)).post
      ((B.spectrum μ i).basis (B.region μ b (i,j)))

lemma size_slot (t : Bin b.mid) : (B.slot F μ b i t).size = Bin.cost t := by
  cases t with
  | none => rw [slot,Piece.size_fixed]; rfl
  | some j =>
    rw [slot]
    exact Piece.size_leaf (B.slotLabel F μ b i j)

lemma eval_slot_some (j : Fin (b.mid-9)) (x : X) :
    (B.slot F μ b i (some j)).eval x = B.part μ b i (some j) x := by
  rw [slot]
  erw [Piece.eval_post,Piece.eval_leaf]
  exact ((B.spectrum μ i).proj_apply (B.region μ b (i,j)) (B.u i x)).symm

variable {B μ b}

lemma op_slot (hb : B.Valid μ b) (t : Bin b.mid) : Op (B.slot F μ b i t).A 1 := by
  cases t with
  | none =>
    rw [slot]
    exact Piece.op_fixed (unit_part hb i none).mean
  | some j =>
    rw [slot]
    exact Piece.op_post (Piece.op_leaf _) ((B.spectrum μ i).basis_op _)

lemma bdd_slot (hb : B.Valid μ b) (t : Bin b.mid) : Bdd μ (B.slot F μ b i t).eval 1 := by
  cases t with
  | none =>
    intro x _
    rw [slot,Piece.eval_fixed]
    exact (unit_part hb i none).mean
  | some j =>
    intro x hx
    rw [eval_slot_some]
    exact unit_part hb _ _ x hx

lemma error_slot {x : X} (hh : B.Heavy μ b ζ x) (hz : 0 ≤ ζ) (t : Bin b.mid) :
    vnorm (B.part μ b i t x - (B.slot F μ b i t).eval x) ≤ ζ := by
  cases t with
  | none =>
    rw [slot,Piece.eval_fixed]
    exact hh i
  | some j =>
    rw [eval_slot_some,sub_self,vnorm_zero]
    exact hz

end Pool

namespace Entry
variable (E : Entry B Z) (F) (μ) (b)

def block (t : E.Choice b) : Piece (smaller F B μ b) E.Space :=
  Piece.tensor (fun i => B.slot F μ b (E.label i) (t i))

lemma size_block (t : E.Choice b) : (E.block F μ b t).size = ∑ i, Bin.cost (t i) := by
  simp only [block,Piece.size_tensor,Pool.size_slot]

variable {E μ b}

lemma op_block (hb : B.Valid μ b) (E : Entry B Z) (t : E.Choice b) :
    Op (E.block F μ b t).A 1 := by
  have h := Piece.op_tensor_const (fun i => B.slot F μ b (E.label i) (t i))
    (fun i => Pool.op_slot F _ hb (t i))
  rw [one_pow] at h
  exact h

lemma error_block {x : X} (hb : B.Valid μ b) (hx : 0 < μ x) (hh : B.Heavy μ b ζ x)
    (hz : 0 ≤ ζ) {E : Entry B Z} (t : E.Choice b) :
    vnorm (E.chunk μ b t x - (E.block F μ b t).eval x) ≤ Fintype.card E.I*ζ := by
  rw [block,Piece.eval_tensor]
  refine (product_telescoping (fun i => Pool.unit_part hb (E.label i) (t i) x hx)
    (fun i => Pool.bdd_slot F (E.label i) hb (t i) x hx)).trans ?_
  refine (sum_le_sum (fun i _ => Pool.error_slot F (E.label i) hh hz (t i))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end Entry
end LogRank.ScaleTerminal
