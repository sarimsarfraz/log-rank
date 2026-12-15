module

public import LogRank.TangentBudget.Bounds
public import LogRank.TangentBudget.Doubling
public import LogRank.TangentBudget.Fixed
public import LogRank.TangentBudget.Initial
public import LogRank.TangentBudget.Stable
public import LogRank.TangentBudget.Trials

/-!
# A single numerical schedule for all tangent blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Rates
variable (c : Rates)

/-- Every condition is valid on the same set of large inputs. No condition
depends on the actual mark, degree or compression chosen during a trial. -/
theorem feasible (L₀ L J : ℕ) :
    ∀ᶠ q in large, Checks (c.plan q) q.K c.C₀ c.C q.D L₀ L c.B c.U J := by
  filter_upwards [Regime.dimension,c.relative L₀,c.projection,c.log_gap,c.regularize J,
    c.rescale,c.stable,c.search,c.trial,c.rank L,c.cost] with
    q hdim hrel hproj hgap hreg hres hstable hsearch htrial hrank hcost
  exact {
    n_eq := rfl
    D₀_eq := rfl
    N_pos := c.N_pos q
    T_pos := c.T_pos q
    m₀_pos := c.first_pos q
    H_ge := c.H_ge q
    G_ge := c.G_mod.ge q
    G₀_ge := c.G₀_mod.ge q
    h_ge := c.h_mod.ge q
    h_le := c.h_le q
    R_ge := c.R_mod.ge q
    w_pos := inv_pos.mpr (c.W_mod.pos q)
    w_le := inv_le_one_of_one_le₀ (c.W_mod.ge q)
    δ_pos := c.delta_pos q
    δ_le := c.delta_le q
    σ_pos := inv_pos.mpr (c.gap_pos q)
    η_pos := inv_pos.mpr (c.Y_mod.pos q)
    η_le := inv_le_one_of_one_le₀ (c.Y_mod.ge q)
    ζ_pos := inv_pos.mpr (c.Z_mod.pos q)
    ε₁_pos := inv_pos.mpr (c.P_mod.pos q)
    εcov_pos := inv_pos.mpr (c.cov_mod.pos q)
    ε_pos := inv_pos.mpr (c.fine_mod.pos q)
    ε_le := c.epsilon_le q
    terminal := q.terminal
    dimension := hdim
    relative := hrel
    signal := (c.signal q).le
    accuracy := c.accuracy q
    projection := hproj
    growth := rfl
    gain := (c.gain q).le
    markov := c.markov q
    sigma := c.sigma q
    gap := c.block_gap q
    log_gap := hgap
    regularize := hreg
    rescale := hres
    stable := hstable
    degree := c.initial_degree q
    search := hsearch
    trial := htrial
    rank := hrank
    precision := fun _ => c.precision q
    compress := c.compress q
    covariance := c.covariance q
    clip := c.clip q
    perturb := c.perturb q
    double := c.double q
    cost := hcost
    coefficient := c.coefficient_bound q
    product := c.product_bound q
    stop := c.stop q
  }

end Rates

/-- A polynomial threshold in D suffices for all the numerical hypotheses. -/
theorem choices {C₀ C : ℝ} (hc₀ : 1 ≤ C₀) (hc : 1 ≤ C) (L₀ L B U J : ℕ) :
    ∃ N : ℕ, ∀ {K : ℝ} {D : ℕ}, 2 ≤ K → 2 ≤ D → (2+(D:ℝ))^N ≤ log K →
      ∃ p, Checks p K C₀ C D L₀ L B U J := by
  let c : Rates := ⟨C₀,C,B,U,hc₀,hc⟩
  obtain ⟨N,hN⟩ := large_iff.mp (c.feasible L₀ L J)
  refine ⟨N,fun {K D} hk hd hK => ?_⟩
  let q : Regime := ⟨K,D,hk,hd⟩
  exact ⟨c.plan q,hN q hK⟩

#print axioms choices

end LogRank.TangentBudget
