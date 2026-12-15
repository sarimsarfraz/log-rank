module
public import LogRank.TangentClip.Physical

/-! Clipping costs at most half a unit of the selected gain on every trial. -/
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

lemma pairing_split (N : Mat V) (hn : Nᵀ = N) (Z D : Matrix I V ℝ) :
    ip Z D - ip (Z*N) D = ip Z (D * (1-N)) := by
  rw [Matrix.mul_sub,Matrix.mul_one,ip_sub_right]
  congr 1
  rw [ip,ip,transpose_mul,hn,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

lemma pairing_difference (hn : Nᵀ = N) (M : Matrix (I × V) Y ℝ)
    (Z : X → U × Y → ℝ) (F : X → Matrix I V ℝ) (A : Matrix (X × U) X ℝ) (x : X) :
    ip (test M Z x) (forward A F x) - payoff M Z F N A x =
      pack (test M Z x) ⬝ᵥ action A (fun t => coords (F t * (1-N))) x := by
  rw [payoff,pairing_split _ hn,← forward_right,← packed_dot,forward_pack]

variable (q : Checks p K C₀ C D L₀ L B H J')
    (hc : Certificate ν (test M Z) Ω p.R N)
    (hf : Dom (physical μ F) Ω.A) (hF : Stable μ η F p.εcov)
include q hc hf hF

lemma small_error :
    rms η (fun x => coords (F x * (1-N))) ≤ p.w/(4*p.G₀) := by
  have hg := q.G₀_pos
  have hw := q.w_pos
  rw [rms]
  simp only [coords_norm]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,(hc.clip_loss hf hF).trans q.clip⟩

lemma clipped_action (hm : Small M) (hs : Supported ρ A) (hr : Shift ρ η d)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hg : Growth p η A y) :
    rms η (action A (fun t => coords (F t * (1-N)))) ≤ p.w/2 := by
  have hh := right_growth hy hs hm (effect_norm (TangentStates.complement hc.effect)) hr hg
  have he := mul_le_mul_of_nonneg_left (small_error q hc hf hF) q.G₀_pos.le
  rw [show p.G₀ * (p.w/(4*p.G₀)) = p.w/4 by have := q.G₀_pos; field_simp] at he
  linarith only [he,hh,q.ε_le]

lemma clipping (hm : Small M) (hs : Supported ρ A) (hr : Shift ρ η d)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hg : Growth p η A y)
    (hz : ∀ x, 0 < η x → fnorm (test M Z x) ≤ 1) :
    η.E (fun x => ip (test M Z x) (forward A F x)) - η.E (payoff M Z F N A) ≤ p.w/2 := by
  have hn : Nᵀ = N := symm_of_psd hc.effect.1
  rw [← Law.E_sub]
  simp only [pairing_difference hn]
  have ht : rms η (fun x => pack (test M Z x)) ≤ 1 := by
    apply rms_le zero_le_one
    intro x hx
    rw [packed_norm]
    exact hz x hx
  refine (le_abs_self _).trans ((rms_cs _ _ _).trans ?_)
  exact (mul_le_mul ht (clipped_action q hc hf hF hm hs hr hy hg) (rms_nn _ _)
    zero_le_one).trans_eq (one_mul _)

end LogRank.TangentClip
