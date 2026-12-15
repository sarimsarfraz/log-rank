module
public import LogRank.TangentRun.Prepare
public import LogRank.TangentRun.Play

/-! The block doubles the nuclear pairing after all changes of law. -/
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

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hreg : Regularization J')
include q hk hreg

variable {F₀ : X → Matrix (Mono W p.n) V ℝ} (g : Block p K C L B H ht μ F₀)

/-- Close the common test on the next regularized law. -/
theorem finish (hslot : l + p.T ≤ p.N*p.T) (hp : Small P) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ F₀ * root ht))
    (hc : Control p K D l P g.ν F₀) (hw : p.Window (j+1) (g.a-18*p.σ)) (hj : j+1 ≤ p.N) :
    ∃ (W' : Type) (_ : Fintype W') (η : Law X) (T : X → Matrix (Mono W' p.n) V ℝ),
      Control p K D (l+p.T) P η T ∧ Regular p K (g.a-18*p.σ) η T ∧
      2 * nuclear (weightedStack μ F₀ * root ht) ≤ nuclear (weightedStack η T * root ht) := by
  obtain ⟨W',_,ρ,T,Q,u⟩ := play q hk (g := g) hslot hp htr hl hc (le_refl p.T)
  obtain ⟨η,hη,hR⟩ := regularize q hk hreg
    (by linarith only [q.window_lower hj hw] : 0 < g.a-18*p.σ)
    (by linarith only [hw.2,q.sigma_small]) hslot u.control
  rw [show g.a-18*p.σ+p.σ = g.a-17*p.σ by ring] at hη
  have ht' := u.change.step hη (q.test_cost hk g.lower)
  have he := u.gains η ht' (fun _ => hη.support)
  refine ⟨W',inferInstance,η,T,u.control.shift hη,hR,?_⟩
  exact doubling q.T_pos (zero_le_one.trans q.h_ge) q.R_pos
    (ScaleNuclear.nonneg _) (ScaleNuclear.nonneg _) q.double he

end LogRank.TangentRun
