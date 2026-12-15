module
public import LogRank.PPTLimitMany.Targets

/-! Continuous marginal replacement for mixtures of powers with all weights fixed. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction
open Sites

variable {A X : Type} {B R S : X → Type}
    [Fintype A] [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

variable {Y : Type} [Fintype Y] (μ : Law Y) (α : Y → State A) (β : ∀ j, Y → State (B j))

variable [∀ j, DecidableEq (B j)] [DecidableEq A]

def repair (M : Mat (System A B R)) : Mat (System A B R) :=
  ∑ y, μ y • matrixProduct R (adjust μ α y (head M))
    (fun j => adjust μ (β j) y (target μ β j M))

lemma continuous_repair :
    Continuous (repair μ α β : Mat (System A B R) → Mat (System A B R)) := by
  unfold repair
  apply continuous_finsetSum
  intro y _
  have hc : Continuous (fun M : Mat (System A B R) => matrixProduct R
      (adjust μ α y (head M)) (fun j => adjust μ (β j) y (target μ β j M))) := by
    apply continuous_matrix
    intro x z
    exact (((continuous_adjust μ α y).comp continuous_head).matrix_elem x.1 z.1).mul
      (continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun s _ =>
        ((continuous_adjust μ (β j) y).comp (continuous_target μ β j)).matrix_elem
          (x.2 j s) (z.2 j s))
  exact (continuous_const (y := μ y)).smul hc

lemma repair_self (hp : ∀ y, 0 < μ y) :
    repair μ α β (family μ α β R).A = (family μ α β R).A := by
  rw [repair]
  simp only [head_family,target_family,adjust_self μ _ hp]
  rfl

theorem repair_exact {H : State (System A B R)} (hs : Symmetric H) :
    ∃ W : State (System A B R),
      W.A = repair μ α β H.A ∧ W.A ∈ convexHull ℝ (powers A B R) ∧
      W.leftMarg = H.leftMarg ∧
      ∀ j s, (Sites.one W j s).rightMarg = (Sites.one H j s).rightMarg := by
  have ha (y : Y) := adjust_density μ α H.leftMarg.mem y
  have hb (j : X) (y : Y) := adjust_density μ (β j) (target_mem μ β H j) y
  let a (y : Y) : State A := ⟨_,(ha y).1,(ha y).2⟩
  let b (j : X) (y : Y) : State (B j) := ⟨_,(hb j y).1,(hb j y).2⟩
  refine ⟨family μ a b R,rfl,family_mem _ _ _,?_,?_⟩
  · rw [family_left]
    exact State.ext (adjust_sum μ α H.leftMarg.mem)
  · intro j s
    rw [family_right]
    exact State.ext ((adjust_sum μ (β j) (target_mem μ β H j)).trans
      (target_symmetric μ β hs j s))

end Correction

end LogRank.PPT
