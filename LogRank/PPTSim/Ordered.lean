module
public import LogRank.PPTSim.Layer

/-! Entropy of an arbitrary ordered family whose labels can be distinguished in one direction. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable [DecidableEq I] [DecidableEq J] {ρ : X → State I} {σ : X → State J}
    {T : Mat (I × J)} {γ : ℝ}

lemma expected_charge (hp : ProductBound) (ht : Measurement T) (hγ : 0 < γ)
    (hs : Separated (discrepancy ρ σ T) γ) (μ : Law X) :
    expectedLogRank μ ≤ 4*charge J γ*holevo μ ρ := by
  have h (S : Finset X) (μ : Law X) (hS : positive μ = S) :
      expectedLogRank μ ≤ 4*charge J γ*holevo μ ρ := by
    induction S using Finset.strongInductionOn generalizing μ with
    | _ S ih =>
      subst S
      have hn := card_pos.mpr (positive_nonempty μ)
      rcases split μ with hu | ⟨t,η,hlt,b,hη⟩
      · exact (expected_le μ).trans (uniform_cost hp ht hγ hs hn hu)
      let u := flat (positive μ) (positive_nonempty μ)
      have hu : log (positive μ).card ≤ 4*charge J γ*holevo u ρ :=
        uniform_cost hp ht hγ hs hn (flat_le _)
      have hm := add_le_add
        (mul_le_mul_of_nonneg_left hu b.lower)
        (mul_le_mul_of_nonneg_left (ih _ hη η rfl) (sub_nonneg.mpr hlt.le))
      refine (rank_split b hlt).trans (hm.trans ?_)
      rw [mul_left_comm t,mul_left_comm (1-t),← mul_add]
      exact mul_le_mul_of_nonneg_left (b.holevo_le ρ)
        (mul_nonneg (by norm_num) (charge_nn _ _))
  exact h _ μ rfl

def rate (J : Type) [Fintype J] (γ : ℝ) := 16*charge J γ

lemma rate_nn (J : Type) [Fintype J] (γ : ℝ) : 0 ≤ rate J γ :=
  mul_nonneg (by norm_num) (charge_nn _ _)

theorem ordered (hp : ProductBound) (ht : Measurement T) (hγ : 0 < γ)
    (hs : Separated (discrepancy ρ σ T) γ) (μ : Law X) (hμ : ∀ i, μ i ≤ 1/2) :
    μ.H ≤ rate J γ * holevo μ ρ := by
  unfold rate
  linarith only [entropy_rank_bound μ hμ,expected_charge hp ht hγ hs μ]

end LogRank.PPT.Sim
