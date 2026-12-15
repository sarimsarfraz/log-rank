module
public import LogRank.PPTMeasure.Main
public import LogRank.PPTTable.Loss

/-! Symmetric probability tables from the two reflected points. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]

variable {μ : Law X} {p : X → Law K} {G : State (X × K)} {z : ℂ}

open Table

def array (G : State (X × K)) (z : ℂ) (u : X × X) : ℝ :=
  weight G z u.1 u.2

def paired (G : State (X × K)) (z : ℂ) := sym (array G z)

lemma reverse (G : State (X × K)) (z : ℂ) (u : X × X) :
    array G (conj z) u = array G z u.swap := by
  simp only [array,weight,← G.cp_adj,conjTranspose_apply,Complex.star_def,
    Complex.norm_conj,Prod.fst_swap,Prod.snd_swap]
  rw [sum_comm]

namespace Good
variable (h : Good μ p G)
include h

lemma raw (hz : z.re = 1/2) : Raw μ (array G z) := by
  refine ⟨fun u => Measure.weight_nn G z u.1 u.2,Measure.weights h hz,fun y => ?_⟩
  calc
    _ = ∑ x, array G (conj z) (y,x) :=
      sum_congr rfl fun x _ => (reverse G z (y,x)).symm
    _ = _ := Measure.weights h (z := conj z) hz y

lemma feasible (hz : z.re = 1/2) : paired G z ∈ Table.feasible μ (bill μ p G) := by
  apply sym_mem (h.raw hz)
  rw [Table.cost,Fintype.sum_prod_type]
  exact Measure.information h hz

omit h in
lemma loss_paired (A : X → X → ℝ) (z : ℂ) :
    loss μ A (paired G z) = μ.E (fun x => A x x) -
      ((∑ u, array G z u * A u.1 u.2) + (∑ u, array G (conj z) u * A u.1 u.2))/2 := by
  rw [paired,loss_sym]
  simp only [reverse]

end Good

end LogRank.PPT.Block
