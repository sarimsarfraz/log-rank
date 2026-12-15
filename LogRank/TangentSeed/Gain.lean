module
public import LogRank.TangentSeed.Prepare
public import LogRank.TangentSeed.Clip
public import LogRank.TangentSeed.Join

/-! Uniform gain on each later law, with only the covariance of the test controlled. -/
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

variable {Θ : Mat V} {p w G e s : ℝ} {ht : Θ.PosSemidef}
    {D B : X → Matrix W V ℝ}

theorem Metric.on_law (h : Metric (weightedStack μ Y) ht p A Ω) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ Y * root ht))
    (hc : Certificate ρ Z Ω R C) (hz : Stable ρ ν Z ε)
    (hr : 0 < R) (he : 0 ≤ ε) (hw : 0 ≤ w) (hg : 0 ≤ G) (he' : ε*G ≤ w/2)
    (he₀ : 0 ≤ e) (hp : 16 * R * e ≤ w)
    (hD : ∀ x, 0 < ν x → fnorm (D x * A) ≤ G)
    (hZ : ∀ x, 0 < ν x → w ≤ ip (Z x * C) (D x * A))
    (hB : ∀ x, 0 < ν x → fnorm (B x - D x) ≤ e) :
    nuclear (weightedStack μ Y * root ht) * (w/(4*R)) ≤ nuclear (weightedStack ν B * root ht) := by
  apply h.robust htr hl (hc.persist hz) hr he hw he' (Y := weightedStack ν D)
  · rw [← weightedStack_mul]
    exact stack_le hg hD
  · rw [← weightedStack_mul,physical_ip]
    exact ν.le_E_of_forall_le hZ
  · rw [← weightedStack_sub]
    exact (mul_le_mul_of_nonneg_left (stack_le he₀ hB) (by positivity : 0 ≤ 16*R)).trans hp

variable {I J : Type} [Fintype I] [Fintype J] {F : X → Matrix I V ℝ} {F' : X → Matrix J V ℝ}

omit [DecidableEq V] in
lemma mean_dom {A B : X → Mat V} (h : ∀ x, 0 < ν x → Dom (A x) (B x)) :
    Dom (matMean ν A) (matMean ν B) := by
  apply Dom.sum
  intro x _
  rcases (ν.nn x).eq_or_lt with hx|hx
  · simp only [← hx,zero_smul]; exact Dom.refl _
  exact (h x hx).scale hx.le

omit [DecidableEq V] in
lemma energy_step (P : Mat V) (hs : 0 ≤ s)
    (h : ∀ x, 0 < ν x → Dom ((F x)ᵀ * F x + s • ((B x)ᵀ * B x)) ((F' x)ᵀ * F' x)) :
    nuclear (weightedStack ν F * P)^2 + s*nuclear (weightedStack ν B * P)^2 ≤
      nuclear (weightedStack ν F' * P)^2 := by
  refine energy_weighted hs ?_ P
  rw [weightedStack_gram,weightedStack_gram,weightedStack_gram]
  have hh := mean_dom h
  rw [matMean_add] at hh
  simpa only [matMean,Finset.smul_sum,smul_comm s] using hh

end LogRank.TangentSeed
