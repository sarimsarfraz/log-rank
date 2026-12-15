module
public import LogRank.TangentSeed.Certificate
public import LogRank.ScaleCuts.Order

/-! Physical covariance bounds from scalar tests on rectangular coefficient fields. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    {μ ν ρ : Law X} {R ε : ℝ} {A C : Mat V} {Ω : State V}
    {Y : X → Matrix U V ℝ} {Z : X → Matrix W V ℝ}

def physical (μ : Law X) (Y : X → Matrix U V ℝ) : Mat V :=
  (weightedStack μ Y)ᵀ * weightedStack μ Y

omit [Fintype V] in
lemma physical_psd (μ : Law X) (Y : X → Matrix U V ℝ) :
    (physical μ Y).PosSemidef := gram_psd _

lemma physical_trace (μ : Law X) (Y : X → Matrix U V ℝ) :
    (physical μ Y).trace = μ.E (fun x => fnorm (Y x)^2) := by
  rw [physical,← hs2_tr,← fnorm_sq,weightedStack_fnorm]

omit [Fintype W] in
lemma physical_mul (μ : Law X) (Y : X → Matrix U V ℝ) (B : Matrix V W ℝ) :
    physical μ (fun x => Y x * B) = Bᵀ * physical μ Y * B := by
  simp only [physical,weightedStack_mul,transpose_mul,Matrix.mul_assoc]

lemma physical_test (μ : Law X) (Y : X → Matrix U V ℝ) (B : Matrix V W ℝ) :
    μ.E (fun x => fnorm (Y x * B)^2) = (B * Bᵀ * physical μ Y).trace := by
  rw [← physical_trace μ (fun x => Y x * B),physical_mul,trace_mul_cycle]

lemma physical_ip (μ : Law X) (Y Z : X → Matrix U V ℝ) :
    ip (weightedStack μ Z) (weightedStack μ Y) = μ.E (fun x => ip (Z x) (Y x)) := by
  simp only [ip,weightedStack_gram,matMean,trace_sum,trace_smul,smul_eq_mul,Law.E]

/-- Testing only squared norms after contractions is sufficient. -/
def Stable (μ ν : Law X) (Y : X → Matrix U V ℝ) (ε : ℝ) : Prop :=
  ∀ B : Mat V, Small B →
    ν.E (fun x => fnorm (Y x * B)^2) ≤ μ.E (fun x => fnorm (Y x * B)^2) + ε^2

lemma Stable.after (h : Stable μ ν Y ε) (hc : Small C) :
    Stable μ ν (fun x => Y x * C) ε := by
  intro B hb
  simpa only [Matrix.mul_assoc] using h (C*B) (hc.comp hb)

lemma Stable.control [DecidableEq V] (h : Stable μ ν Z ε)
    (hd : Dom (physical μ Z) (R^2 • Ω.A)) : Controlled (weightedStack ν Z) Ω R ε := by
  change ∃ Δ : Mat V, Δ.PosSemidef ∧ Δ.trace ≤ ε^2 ∧ Dom (physical ν Z) (R^2 • Ω.A + Δ)
  refine ScaleCuts.order_of_trace (physical_psd ν Z) Ω.psd (sq_nonneg R) ?_
  intro T ht
  have hh := h Tᵀ ht.transpose
  rw [physical_test,physical_test,transpose_transpose] at hh
  have hs := hd.pair (gram_psd T)
  rw [trace_mul_comm,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm Ω.A] at hs
  exact hh.trans (add_le_add_left hs _)

end LogRank.TangentSeed
