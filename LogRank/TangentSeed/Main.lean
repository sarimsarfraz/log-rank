module
public import LogRank.TangentSeed.Gain

/-! Accumulating gains on a common terminal law, one trial at a time. -/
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
    {I J : Type} [Fintype I] [Fintype J] {F : X → Matrix I V ℝ} {F' : X → Matrix J V ℝ}

def earned (i : ℕ) (s L w R : ℝ) : ℝ := i * s * (L * (w/(4*R)))^2

theorem Metric.increment (h : Metric (weightedStack μ Y) ht p A Ω) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ Y * root ht))
    (hc : Certificate ρ Z Ω R C) (hz : Stable ρ ν Z ε)
    (hr : 0 < R) (he : 0 ≤ ε) (hw : 0 ≤ w) (hg : 0 ≤ G) (he' : ε*G ≤ w/2)
    (he₀ : 0 ≤ e) (hp : 16 * R * e ≤ w)
    (hD : ∀ x, 0 < ν x → fnorm (D x * A) ≤ G)
    (hZ : ∀ x, 0 < ν x → w ≤ ip (Z x * C) (D x * A))
    (hB : ∀ x, 0 < ν x → fnorm (B x - D x) ≤ e)
    (hs : 0 ≤ s)
    (hstep : ∀ x, 0 < ν x → Dom ((F x)ᵀ * F x + s • ((B x)ᵀ * B x)) ((F' x)ᵀ * F' x))
    {i : ℕ} (hprev : earned i s (nuclear (weightedStack μ Y * root ht)) w R ≤
      nuclear (weightedStack ν F * root ht)^2) :
    earned (i+1) s (nuclear (weightedStack μ Y * root ht)) w R ≤
      nuclear (weightedStack ν F' * root ht)^2 := by
  have hh := h.on_law htr hl hc hz hr he hw hg he' he₀ hp hD hZ hB
  have hp' : 0 ≤ nuclear (weightedStack μ Y * root ht) := ScaleNuclear.nonneg _
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hs
  refine le_trans ?_ (energy_step (root ht) hs hstep)
  unfold earned at *
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hu,hprev]

theorem doubling {T : ℕ} {h L M : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (hr : 0 < R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hd : 8*R ≤ w*√h)
    (he : earned T (h/T) L w R ≤ M^2) : 2 * L ≤ M := by
  have hn : 0 < (T:ℝ) := by positivity
  rw [earned,mul_div_cancel₀ _ hn.ne'] at he
  have hs : √h*(L*(w/(4*R))) ≤ M := by
    apply le_of_sq_le_sq _ hM
    rwa [mul_pow,sq_sqrt hh]
  refine le_trans ?_ hs
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd hL]

end LogRank.TangentSeed
