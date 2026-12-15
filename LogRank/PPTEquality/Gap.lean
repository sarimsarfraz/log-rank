module
public import LogRank.PPTSim.Main

/-! The score gap for equality controls the entire off-diagonal mass of a coupling. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


open Sim

abbrev bits (n : ℕ) := Fin n → Bool

def same (x y : X) : Bool := decide (x = y)

lemma bits_card (n : ℕ) : Fintype.card (bits n) = 2^n := by
  simp [bits]

variable {μ : Law X} {p : Law (X × X)} {ρ : X → State I} {σ : X → State J}
    {T : Mat (I × J)} {γ ε : ℝ}

lemma marginal (hc : Coupling μ p) (g : X → ℝ) :
    p.E (fun z => g z.2) = μ.E g := by
  simp only [Law.E,Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [← Finset.sum_mul,hc.2.1]

variable [DecidableEq I] [DecidableEq J]

lemma gap (hd : Decides same ρ σ T γ) (hc : Coupling μ p) :
    2 * γ * p.E mismatch ≤ μ.E (fun i => score T (ρ i) (σ i)) -
      p.E (fun z => score T (ρ z.1) (σ z.2)) := by
  rw [← marginal hc,← Law.E_sub,← Law.E_mul_left]
  refine p.E_mono fun ⟨i,j⟩ _ => ?_
  by_cases he : i = j
  · simp [mismatch,he]
  · have h₁ : 1/2+γ ≤ score T (ρ j) (σ j) := by simpa [same] using hd.2 j j
    have h₂ : score T (ρ i) (σ j) ≤ 1/2-γ := by simpa [same,he] using hd.2 i j
    rw [mismatch,ite_eq_right he,mul_one]
    linarith only [h₁,h₂]

lemma coupling (hp : ProductBound) (hd : Decides same ρ σ T γ) (μ : Law X) (hε : 0 < ε) :
    ∃ p : Law (X × X), Coupling μ p ∧ 2 * γ * p.E mismatch ≤ ε ∧
      info μ p ≤ log (Fintype.card I) * log (Fintype.card J) / ε^2 := by
  obtain ⟨p,hc,hi,ht⟩ := hp μ ρ σ ε hε
  refine ⟨p,hc,(gap hd hc).trans ((le_abs_self _).trans (ht T hd.1.test)),hi.trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul (holevo_le _ _) (holevo_le _ _)
    (holevo_nn _ _) ((holevo_nn _ _).trans (holevo_le μ ρ))) (sq_nonneg _)

end LogRank.PPT.EqComm
