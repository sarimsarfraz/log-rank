module
public import LogRank.PPTMirror.Main
public import LogRank.PPTEntropy.Channel

/-! The entropy change on removing a register is bounded by its log dimension. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq I]
  [DecidableEq J] [DecidableEq K] [DecidableEq X] [DecidableEq S] [DecidableEq R]

variable (G : State (A × B))

/-- Strong subadditivity with the conditioning site one-dimensional. -/
lemma subadd : G.H ≤ G.leftMarg.H + G.rightMarg.H := by
  let e : (A × B) × Unit ≃ A × B := Equiv.prodPUnit _
  have h₁ : (G.pull (first e)).rightMarg = G.rightMarg.pull (Equiv.prodPUnit B) := by
    apply State.ext
    ext
    simp only [State.rightMarg_apply,State.pull_apply]
    rfl
  have h₂ : (G.pull (second e)).rightMarg = G.leftMarg.pull (Equiv.prodPUnit A) := by
    apply State.ext
    ext
    simp only [State.rightMarg_apply,State.leftMarg_apply,State.pull_apply]
    rfl
  have hn := nonneg G e
  rw [conditional,h₁,h₂,State.pull_entropy,State.pull_entropy] at hn
  linarith only [hn,(G.pull e).rightMarg.H_nn]

def potential : ℝ := G.rightMarg.H - G.H

lemma potential_lower : -log (Fintype.card A:ℝ) ≤ potential G := by
  unfold potential
  linarith only [subadd G,G.leftMarg.H_le]

lemma potential_upper : potential G ≤ log (Fintype.card A:ℝ) := by
  have h := entropy_push_dim (G := G) (W := (G.pull (Equiv.refl _)).rightMarg)
    (erase_iso (Equiv.refl (A × B))) (erase_push _ G)
  rw [State.pull_refl] at h
  exact sub_le_iff_le_add'.mpr h

end LogRank.PPT.Mirror
