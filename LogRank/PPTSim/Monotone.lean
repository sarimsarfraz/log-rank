module
public import LogRank.PPTSim.Ordered

/-! Arbitrary probabilities on labels with an order and one-sided test separation. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable [DecidableEq I] [DecidableEq J] {ρ : X → State I} {σ : X → State J}
    {T : Mat (I × J)} {γ : ℝ}

theorem ordered_general (hp : ProductBound) (ht : Measurement T) (hγ : 0 < γ)
    (hs : Separated (discrepancy ρ σ T) γ) (μ : Law X) :
    μ.H ≤ 8*charge J γ*holevo μ ρ + log 2 := by
  linarith only [entropy_rank μ,expected_charge hp ht hγ hs μ]

variable [LinearOrder X]

theorem ordered_tests (hp : ProductBound) (ht : Measurement T)
    (ha : ∀ i, 99/100 ≤ score T (ρ i) (σ i))
    (hb : ∀ i j, j < i → score T (ρ i) (σ j) ≤ 1/100) (μ : Law X) :
    μ.H ≤ 8*charge J (49/100)*holevo μ ρ + log 2 := by
  apply ordered_general hp ht (by norm_num : (0:ℝ) < 49/100) (σ := σ)
  have h (i j : X) (he : j < i) :
      4*((49:ℝ)/100)^2 ≤ difference (discrepancy ρ σ T) (i,j) := by
    have h₁ := ha j
    have h₂ := hb i j he
    change _ ≤ (score T (ρ i) (σ j) - score T (ρ j) (σ j))^2
    nlinarith only [h₁,h₂,sq_nonneg (score T (ρ i) (σ j) - score T (ρ j) (σ j) + 98/100)]
  intro i j hij
  rcases lt_or_gt_of_ne hij with he|he
  · exact (h j i he).trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact (h i j he).trans (le_add_of_nonneg_right (sq_nonneg _))

end LogRank.PPT.Sim
