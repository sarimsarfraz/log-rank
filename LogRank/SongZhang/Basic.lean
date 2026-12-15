module
public import LogRank.PowersEntropy.Basic

/-! Notation for the Song–Zhang rank argument. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]

/-- Squared Hilbert–Schmidt norm. -/
def hs2 (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

/-- Uncentered second moment. -/
def second (p : Law X) (u : X → ι → ℝ) : Mat ι :=
  ∑ x, p x • projector (u x)

def White [DecidableEq ι] (p : Law X) (u : X → ι → ℝ) : Prop :=
  second p u = 1

/-- The variance bound in coordinates with identity second moment. -/
def Quadratic (p : Law X) (u : X → ι → ℝ) (V : ℝ) : Prop :=
  ∀ F : Mat ι, p.E (fun x => (quad F (u x) - F.trace)^2) ≤ V * hs2 F

end LogRank.SongZhang
