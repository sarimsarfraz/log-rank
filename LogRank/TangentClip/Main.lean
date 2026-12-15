module
public import LogRank.TangentClip.Loss

/-! The common physical test and normalized trial hypotheses. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentClip
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget TangentPoint ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype I]
    [Fintype J] [Fintype Y] {μ ν ρ η : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ}
    {A : Matrix (X × U) X ℝ} {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' : ℕ}

variable {M : Matrix (I × V) Y ℝ} {F : X → Matrix I V ℝ} {d : ℝ}

open CubePower
variable [DecidableEq V] {Ω : State V} {N : Mat V}

open TangentCoarse (rate gain)

theorem pairing (q : Checks p K C₀ C D L₀ L B H J')
    (hi : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v) (hm : Small M)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hz : Bdd ρ Z 1)
    (hc : Certificate ν (test M Z) Ω p.R N)
    (hf : Dom (physical μ F) Ω.A)
    (hF : ∀ η, Change ρ η (K^(2*rate)) → Stable μ η F p.εcov) :
    Pairing p K B ρ y Z (payoff M Z F N) := by
  intro η A hr hs hg ha hu
  have ht : ∀ x, 0 < η x → fnorm (test M Z x) ≤ 1 := by
    intro x hx
    rw [test_norm hi]
    exact hz.shift hr x hx
  constructor
  · have hl := clipping q hc hf (hF η hr) hm hs hr hy hu ht
    simp only [pairing_eq hi hy hs,Law.E_mul_left] at hl
    linarith only [hl,hg,q.gain,q.w_pos]
  refine le_trans (η.E_mono ?_) (mean_sq hi hy hs ha)
  intro x hx
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (ip_bound _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right ((hc.bounded x).trans (ht x hx)) (fnorm_nn _)).trans_eq
    (one_mul _)

omit [DecidableEq V] in
lemma physical_bound
    (hi : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hs : Supported ρ A) {x : X} (ha : vnorm (action A y x) ≤ p.G/2) :
    fnorm (forward A F x) ≤ p.G := by
  rw [forward_norm hi hy hs]
  linarith only [ha]

end LogRank.TangentClip
