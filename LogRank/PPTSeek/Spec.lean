module
public import LogRank.PPTBlock.Table
public import LogRank.PPTTable.Main

/-! The one-step statement used to construct the universal coupling. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Table LogRank.PPT.Dual

/-- A potential for one block state and a prospective second encoder. -/
abbrev Potential (X : Type) [Fintype X] :=
  ∀ {K J : Type} [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J],
    State (X × K) → (X → State J) → ℝ

def AppendStatement : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (μ : Law X),
    ∃ Φ : Potential X,
      ∀ {K : Type} [Fintype K] [DecidableEq K] {p : X → Law K} {G : State (X × K)},
        Good μ p G →
        (∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J),
          (∀ x, (σ x).A.PosDef) → 0 ≤ Φ G σ ∧ Φ G σ ≤ holevo μ σ) ∧
        ∀ {I : Type} [Fintype I] [DecidableEq I] (ρ : X → State I),
          (∀ x, (ρ x).A.PosDef) →
          ∃ (q : X → Law (I × K)) (W : State (X × (I × K))), Good μ q W ∧
            bill μ q W ≤ bill μ p G + holevo μ ρ ∧
            ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J),
              (∀ x, (σ x).A.PosDef) → ∀ T : Mat (I × J), Test T → ∀ s : ℝ, 0 < s →
                Certificate (fun z => loss μ (fun x y => score T (ρ x) (σ y)) (paired G z))
                  ((Φ W σ - Φ G σ)/s - s/2)
end LogRank.PPT.Block
