module
public import LogRank.TangentRun.Regular

/-! A fixed test can be used on each trial law and on the final law. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

/-- One test, one metric and one clipping matrix, fixed over all trials of this block. -/
structure Block (p : Plan) (K C : ℝ) (L B H : ℕ) {Θ : Mat V} (ht : Θ.PosSemidef)
    (μ : Law X) (F : X → Matrix I V ℝ) where
  ν : Law X
  a : ℝ
  lower : 0.10 ≤ a
  U : Type
  [marks : Fintype U]
  Y : Type
  [space : Fintype Y]
  M : Matrix (I × V) Y ℝ
  iso : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v
  small : Small M
  size : (Fintype.card Y:ℝ) ≤ K^p.D₀
  t : ℝ
  R : Mat V
  Ω : State V
  metric : Metric (weightedStack μ F) ht t R Ω
  y : X → Y → ℝ
  bounded : Bdd ν y 1
  decode : ∀ x, 0 < ν x → coords (F x * R) = (2:ℝ) • (M *ᵥ y x)
  Z : X → U × Y → ℝ
  m : ℕ
  α : ℝ
  search : Test ν y Z K p.D₀ α p.δ p.σ a C p.m₀ m L B H
  N : Mat V
  clip : Certificate ν (test M Z) Ω p.R N
  source : ∀ η, Shift ν η (K^(a-16*p.σ)) →
    Stable μ η (fun x => F x * R) p.εcov

attribute [instance] Block.marks Block.space

namespace Block
variable (b : Block p K C L B H ht μ F)

lemma possible : p.possible B b.m := ⟨b.search.2.2.2.2.1,b.search.2.2.2.2.2.1⟩

lemma enough : K^rate ≤ (Fintype.card b.U:ℝ) := b.search.2.2.1

lemma allowed : TangentCoarse.Trial b.ν b.y b.Z K p.D₀ p.δ p.σ b.a C b.m L B H :=
  b.search.2.2.2.2.2.2.2.2

lemma test_bdd : Bdd b.ν b.Z 1 := b.search.2.2.2.2.2.2.1

lemma scalar : Scalar b.ν K (b.a-14*p.σ) b.Z := b.search.2.2.2.2.2.2.2.1

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
include q hk

lemma test_stable (hn : Shift b.ν η (K^(b.a-16*p.σ))) :
    Stable b.ν η (test b.M b.Z) p.εcov := by
  have hr : p.σ ≤ b.a-14*p.σ := by linarith [b.lower,q.sigma_small]
  have hh := hn.mono (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ K)
    (by linarith [q.σ_pos] : b.a-16*p.σ ≤ b.a-14*p.σ-p.σ))
  exact stability q hk b.test_bdd b.scalar hr hh zero_lt_one (by linarith [q.H_ge])
    (test_observable b.small _ _)

lemma trial_pairing (hr : Shift b.ν ρ (K^(b.a-17*p.σ))) :
    Pairing p K B ρ b.y b.Z (payoff b.M b.Z (fun x => F x * b.R) b.N) := by
  apply pairing q b.iso b.small (fun x hx => b.decode x (hr.support hx)) (b.test_bdd.shift hr)
    b.clip b.metric.physical
  intro η he
  apply b.source
  refine hr.step he ?_
  have h₁ := q.absorb hk (b.a-17*p.σ)
  rw [show b.a-17*p.σ+p.σ = b.a-16*p.σ by ring] at h₁
  have h₂ := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ K)
    (by unfold rate; linarith [q.sigma_small,b.lower] : 2*rate ≤ b.a-17*p.σ)
  linarith only [h₁,h₂,rpow_pos_of_pos (by linarith : 0 < K) (b.a-17*p.σ)]

end Block

end LogRank.TangentRun
