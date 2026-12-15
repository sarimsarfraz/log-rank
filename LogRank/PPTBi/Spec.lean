module
public import LogRank.PPTMirror.Spec
public import LogRank.PPTSites.Single

/-! The bipartite approximation problem with both marginal equalities. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

/-- The constraints apply to matrices, even in the middle of an
iteration when erasing quantum flags need not preserve positivity. -/
def Close (M N : Mat (A × B)) (ε : ℝ) : Prop :=
  reduce (Equiv.refl (A × B)) N = reduce (Equiv.refl (A × B)) M ∧
  reduce (Equiv.prodComm B A) N = reduce (Equiv.prodComm B A) M ∧
  ∀ T : Mat (A × B), Test T → |readout T M - readout T N| ≤ ε

/-- Uniform in the dimension of B, with natural logarithms. -/
def Approximation (C : ℝ) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] {k : ℕ} (i : Fin k)
    (G : State (A × (Fin k → B))), Site.Symmetric G →
    ∃ W : State (A × B),
      W.A ∈ convexHull ℝ (Set.range fun p : State A × State B => p.1.A ⊗ₖ p.2.A) ∧
      Close (Site.one G i).A W.A (C * √(log (Fintype.card A:ℝ) / k))

end LogRank.PPT.Bi
