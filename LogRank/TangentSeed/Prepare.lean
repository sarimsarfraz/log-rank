module
public import LogRank.TangentSeed.Coords
public import LogRank.TangentSeed.Robust
public import LogRank.TangentResidual.Main

/-! From a small projected square to a bounded metric with substantial variance. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] {μ ν ρ : Law X} {R ε : ℝ} {A C : Mat V} {Ω : State V}
    {Y : X → Matrix U V ℝ} {Z : X → Matrix W V ℝ}

variable {Θ : Mat V} {p : ℝ} {ht : Θ.PosSemidef}

omit [DecidableEq V] in
lemma stack_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, 0 < μ x → fnorm (Y x) ≤ r) :
    fnorm (weightedStack μ Y) ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [weightedStack_fnorm]
  exact μ.E_le_of_forall_le fun x hx => pow_le_pow_left₀ (fnorm_nn _) (h x hx) 2

lemma Metric.physical (h : Metric (weightedStack μ Y) ht p A Ω) :
    Dom (TangentSeed.physical μ (fun x => Y x * A)) Ω.A := by
  rw [TangentSeed.physical,weightedStack_mul]
  exact h.dom

lemma Metric.average (h : Metric (weightedStack μ Y) ht p A Ω) :
    μ.E (fun x => fnorm (Y x * A)^2) ≤ 1 := by
  rw [← weightedStack_fnorm μ (fun x => Y x*A),weightedStack_mul]
  exact h.energy

lemma Metric.variance (h : Metric (weightedStack μ Y) ht p A Ω)
    {δ : ℝ} (hd : 0 ≤ δ)
    (he : δ * nuclear (weightedStack μ Y * root ht) <
      nuclear (weightedStack μ (center μ Y) * root ht)) :
    δ^2/4 < μ.E (fun x => fnorm (center μ (fun t => Y t * A) x)^2) := by
  rw [← weightedStack_fnorm,center_mul,weightedStack_mul]
  exact h.variation hd he

variable {I : Type} [Fintype I] {s : I → V → ℝ} {μ₀ : Law I}
    {n : ℕ} {f : X → Matrix (Graded W n) V ℝ} {P : Mat (V × V)} {H M η κ ζ : ℝ}

theorem prepare (hn : 1 ≤ n) (hr : Relative μ₀ s M η)
    (htr : (second μ₀ s).trace ≤ 4) (hs : ∀ x, 0 < μ x → Symmetric (f x))
    (hh : 1 ≤ H) (hf : ∀ x, 0 < μ x → fnorm (f x) ≤ H)
    (hl : 1/2 ≤ TangentResidual.pairing μ₀ s μ f)
    (he : H^2 * η ≤ residualGain n M * (1/2)^2)
    (hp : Pᵀ = P) (hd : fnorm (doubleSample μ₀ s) ≤ 9)
    (hk : fnorm (doubleSample μ₀ s - doubleSample μ₀ s * P) ≤ κ)
    (hz : ∀ x, 0 < μ x → fnorm (square (f x) * P) ≤ ζ)
    (hb : 9*ζ + productBound n * H^2 * κ ≤ residualGain n M * (1/2)^2) :
    ∃ p A Ω, Metric (weightedStack μ f) (second_psd μ₀ s) p A Ω ∧
      residualGain n M ^ 2/4 < μ.E (fun x => fnorm (center μ (fun t => f t*A) x)^2) := by
  obtain ⟨p,A,Ω,h⟩ := metric (X := weightedStack μ f) (second_psd μ₀ s) htr hl
  have hu := TangentResidual.projected hn hr hs hh (stack_le (by linarith) hf)
    (by norm_num : (0:ℝ) < 1/2) hl he hp hd hk hz hb
  exact ⟨p,A,Ω,h,h.variance (residualGain_pos _ _).le hu⟩

end LogRank.TangentSeed
