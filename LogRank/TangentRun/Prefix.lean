module
public import LogRank.TangentRun.Projection

/-! Weighted gains on whatever terminal law is selected later. -/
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

variable {b : Block p K C L B H ht μ F} {i : ℕ}
    {T : X → Matrix (Mono W p.n) V ℝ} {Q : Matrix I (Mono W p.n) ℝ}

/-- At prefix i of a block beginning at offset l, any affordable terminal law
supported on the current set can redeem every gain so far. -/
structure Prefix (b : Block p K C L B H ht μ F) (P : Mat (V × V)) (l i : ℕ) (ρ : Law X)
    (T : X → Matrix (Mono W p.n) V ℝ) (Q : Matrix I (Mono W p.n) ℝ) : Prop where
  change : Shift b.ν ρ ((i:ℝ)*p.toll K)
  control : Control p K D (l+i) P ρ T
  small : Small Q
  recover : ∀ x, 0 < ρ x → Q * T x = F x
  gains : ∀ η, Shift b.ν η (K^(b.a-16*p.σ)) → (∀ x, 0 < η x → 0 < ρ x) →
    earned i p.s (nuclear (weightedStack μ F * root ht)) p.w p.R ≤
      nuclear (weightedStack η T * root ht)^2

namespace Prefix
variable (u : Prefix (D := D) b P l i ρ T Q)
    (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)

include u q hk

lemma affordable (hi : i ≤ p.T) : Shift b.ν ρ (K^(b.a-17*p.σ)) :=
  u.change.mono (q.trial_cost hk b.lower hi)

lemma gain (hi : i ≤ p.T) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ F * root ht))
    {A : Matrix (X × b.U) X ℝ} (hs : Supported ρ A)
    {R : X → Matrix (b.U × Mono W p.n) V ℝ}
    (he : ∀ x, 0 < η x → p.w ≤ payoff b.M b.Z (fun t => F t * b.R) b.N A x ∧
      vnorm (action A b.y x) ≤ p.G/2 ∧ Short (R x) ∧
      fnorm (forward A T x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁)
    (hη : Shift b.ν η (K^(b.a-16*p.σ))) (hρ : ∀ x, 0 < η x → 0 < ρ x) :
    earned (i+1) p.s (nuclear (weightedStack μ F * root ht)) p.w p.R ≤
      nuclear (weightedStack η (fun x => TangentFock.step p.s (T x) (R x)) * root ht)^2 := by
  have hcost := u.affordable q hk hi
  refine b.metric.increment htr hl b.clip (b.test_stable q hk hη) q.R_pos q.εcov_pos.le
    q.w_pos.le q.G_pos.le q.covariance (e := ((p.n:ℝ)+1)*p.ε₁)
    (by have := q.ε₁_pos; positivity) (by rw [← mul_assoc]; exact q.perturb)
    (D := forward A F) (B := fun x => onMark b.U Q * R x)
    ?_ ?_ ?_ q.s_pos.le ?_ (u.gains η hη hρ)
  · intro x hx
    rw [← forward_right]
    exact physical_bound b.iso (fun y hy => b.decode y (hcost.support hy)) hs (he x hx).2.1
  · intro x hx
    rw [← forward_right]
    exact (he x hx).1
  · exact fun x hx => (projection_error u.small hs u.recover x (R x)).trans (he x hx).2.2.2
  exact fun x hx => gram_lower u.small q.s_pos.le (T x) (he x hx).2.2.1

end Prefix

end LogRank.TangentRun
