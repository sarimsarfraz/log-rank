module
public import LogRank.PPTEntropy.Channel
public import LogRank.PPTPower.Analytic

/-! Label blocks in a state and their measured information. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]

/-- The label blocks are diagonal in the auxiliary coordinate.
The index type of the auxiliary space is common to all labels. -/
structure Good (μ : Law X) (p : X → Law K) (G : State (X × K)) : Prop where
  full : ∀ x, 0 < μ x
  positive : ∀ x k, 0 < p x k
  pd : G.A.PosDef
  block : ∀ x k l, G.A (x,k) (x,l) = if k = l then ((μ x * p x k : ℝ) : ℂ) else 0

/-- Weight of the block with column label x and row label y. -/
def weight (G : State (X × K)) (z : ℂ) (x y : X) : ℝ :=
  ∑ k, ∑ l, ‖G.cp z (y,l) (x,k)‖^2

def bill (μ : Law X) (p : X → Law K) (G : State (X × K)) : ℝ :=
  G.H - μ.E (fun x => (p x).H)

def Information : Prop :=
  ∀ {X K : Type} [Fintype X] [Fintype K] [DecidableEq X] [DecidableEq K]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}, Good μ p G →
    ∀ {z : ℂ}, z.re = 1/2 →
      ∑ x, ∑ y, weight G z x y *
        (Real.log (weight G z x y) - Real.log (μ x * μ y)) ≤ bill μ p G

end LogRank.PPT.Block
