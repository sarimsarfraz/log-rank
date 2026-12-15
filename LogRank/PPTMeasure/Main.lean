module
public import LogRank.PPTMeasure.Terms

/-! The measured block information is bounded by the entropy gain. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


theorem information : Block.Information := by
  intro X K _ _ _ _ μ p G h z hz
  have he := sum_nonpos (s := univ) fun x _ => delta_nonpos h hz x
  rw [derivative_sum h hz] at he
  rw [bill]
  linarith only [he]

end LogRank.PPT.Measure
