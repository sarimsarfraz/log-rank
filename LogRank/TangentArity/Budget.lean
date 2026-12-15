module
public import LogRank.TangentArity.Program
public import LogRank.TangentArity.Check
public import LogRank.TangentArity.Approximation
public import LogRank.TangentArity.Bridge
public import LogRank.TangentArity.Spec

/-! Quantitative requirements for the cut and grouping stages. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

open ScaleCuts

def CutBudget (I : Type) [Fintype I] (m j : ℕ) (S k q C P δ : ℝ) (L Lr : ℕ) :=
  let d := (Fintype.card I : ℝ)
  ∀ (W : Type) [Fintype W], Fintype.card W = Fintype.card I ^ j →
    ∃ (b c t r M D E R ε U : ℝ) (w : ℕ),
      ManyParams I j k D ε L ∧
      P^2 * (gain C D j / d^j) ≤ b/2 ∧ P^2 * (8*ε^2) ≤ δ^2/4 ∧
      0 ≤ b ∧ 0 < c ∧ 0 ≤ t ∧ b ≤ c*t ∧ d^j * P^2 ≤ r*d ∧
      LowParams (Fin m → I) (I × W) k P c r δ M E Lr m ∧
      (j = 1 → P^2 ≤ c*q^25) ∧
      PencilParams I W d k t D R L ∧
      (2*multiplier C D 1)^2 + d * exp (-(k^(1/2:ℝ))) ≤ S^(4*j) ∧
      d * (P^2*t) ≤ U^2 ∧ GramParams (Fin m → I) k U δ w

/-- The parameters for one pair of tensor powers, with one cut budget for
each number of designated output slots. -/
structure Budget (I : Type) [Fintype I] (m n p A m₀ : ℕ)
    (S k q C D Z : ℝ) (L Lr : ℕ) : Prop where
  base : 1000 ≤ S
  count : (m:ℝ)+1 ≤ S
  order : 2 ≤ p
  width : 0 ≤ bandWidth D S
  top : bandWidth D S / 8 ≤ log (S^p)
  cost : log (S^p) + 1 ≤ S
  levels : bandWidth D S / 8 + 1 ≤ Z
  terms : (p:ℝ) ≤ Z
  envelope : S^(2000*p) ≤ q
  room : Room k q
  dimension : q^50 ≤ (Fintype.card I:ℝ)
  long : (5000*S*S^1000)^10 ≤ (n:ℝ)
  short : (n:ℝ) ≤ q
  soft : ∀ j : ℕ, 2 ≤ j → j ≤ p → S^(100*j) ≤ Z * (m₀:ℝ)^(j^A)
  cuts : ∀ j : ℕ, 1 ≤ j → j ≤ 2*p →
    CutBudget I m j S k q C (S^p) (1/S^(1000*p)) L Lr

end LogRank.TangentArity.Cut
