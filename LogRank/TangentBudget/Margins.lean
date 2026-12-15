module

public import LogRank.TangentBudget.Bounds

/-!
# Rate margins for successive tangent blocks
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

namespace Plan

/-- A block starts with rate r, after j completed blocks. -/
def Window (p : Plan) (j : ℕ) (r : ℝ) : Prop :=
  0.19 - (j:ℝ)*(20+12*(levels p.D₀:ℝ))*p.σ ≤ r ∧ r ≤ 0.20

/-- The regularization budget at one trial plus the cost of the final event. -/
def toll (p : Plan) (K : ℝ) : ℝ := K^(2*rate) + 2*log (10^4*p.G/p.w)

lemma window_zero (p : Plan) : p.Window 0 0.19 := by norm_num [Window]

end Plan

namespace Checks
variable {p : Plan} {K C₀ C r a : ℝ} {D L₀ L B U J j : ℕ}
  (q : Checks p K C₀ C D L₀ L B U J)
include q

lemma n_ge : 1 ≤ p.n := by rw [q.n_eq]; omega
lemma D₀_ge : 2 ≤ p.D₀ := by rw [q.D₀_eq]; linarith [Nat.cast_nonneg (α := ℝ) D]
lemma G_pos : 0 < p.G := zero_lt_one.trans_le q.G_ge
lemma H_pos : 0 < p.H := by linarith [q.H_ge]
lemma G₀_pos : 0 < p.G₀ := zero_lt_one.trans_le q.G₀_ge
lemma R_pos : 0 < p.R := zero_lt_one.trans_le q.R_ge
lemma ε_one : p.ε ≤ 1 := q.ε_le.trans (by linarith [q.w_le])

lemma sigma_small : p.σ ≤ 1/10^4 :=
  q.sigma.trans (one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (by simp)))

lemma sigma_levels : 12*(levels p.D₀:ℝ)*p.σ ≤ 0.01 := by
  have h := (le_div_iff₀ (by positivity)).mp q.sigma
  nlinarith only [h,q.σ_pos]

lemma sigma_margin (hk : 2 ≤ K) : 10^6 ≤ K^p.σ := by
  have h := (div_le_iff₀ q.σ_pos).mp q.log_gap
  rw [rpow_def_of_pos (by linarith : 0 < K)]
  exact le_trans (by linarith) (add_one_le_exp _)

lemma log_margin : 10^6/p.σ ≤ log K :=
  (div_le_div_of_nonneg_right (by norm_num) q.σ_pos.le).trans q.log_gap

lemma window_lower (hj : j ≤ p.N) (hr : p.Window j r) : 0.12 ≤ r := by
  have h : (j:ℝ) * (20 + 12*(levels p.D₀:ℝ)) ≤
      100*((levels p.D₀:ℝ)+2)*((p.N:ℝ)+1) := by
    rw [mul_comm (j:ℝ)]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · linarith [Nat.cast_nonneg (α := ℝ) (levels p.D₀)]
    exact (Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [hr.1,(mul_le_mul_of_nonneg_right h q.σ_pos.le).trans q.gap]

lemma search_lower (hr : 0.12 ≤ r) : 0.11 ≤ r-p.σ := by
  linarith only [q.sigma_small,hr]

lemma test_lower (hr : 0.12 ≤ r)
    (ha : r-p.σ-12*(levels p.D₀:ℝ)*p.σ ≤ a) : 0.10 ≤ a := by
  linarith only [q.sigma_small,q.sigma_levels,hr,ha]

lemma window_next (hr : p.Window j r)
    (ha : r-p.σ-12*(levels p.D₀:ℝ)*p.σ ≤ a) (ha' : a ≤ r-p.σ) :
    p.Window (j+1) (a-18*p.σ) := by
  rw [Plan.Window,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [q.σ_pos,hr.1,hr.2,ha,ha']

lemma first_cost (hk : 2 ≤ K) :
    K^(0.19+p.σ) ≤ K^(1/4:ℝ) :=
  rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [q.sigma_small])

lemma restriction_nonneg : 0 ≤ 2*log (10^4*p.G/p.w) := by
  have h : 1 ≤ 10^4*p.G/p.w := (le_div_iff₀ q.w_pos).mpr (by linarith [q.G_ge,q.w_le])
  exact mul_nonneg (by norm_num) (log_nonneg h)

lemma toll_nonneg (hk : 2 ≤ K) : 0 ≤ p.toll K :=
  add_nonneg (rpow_pos_of_pos (by linarith : 0 < K) _).le q.restriction_nonneg

lemma trial_cost (hk : 2 ≤ K) (ha : 0.10 ≤ a) {t : ℕ} (ht : t ≤ p.T) :
    (t:ℝ)*p.toll K ≤ K^(a-17*p.σ) :=
  ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (q.toll_nonneg hk)).trans q.cost).trans
    (rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [q.sigma_small,ha]))

lemma absorb (hk : 2 ≤ K) (x : ℝ) :
    3*K^x ≤ K^(x+p.σ) := by
  rw [rpow_add (by linarith : 0 < K),mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [q.sigma_margin hk]) (by positivity)

lemma test_cost (hk : 2 ≤ K) (ha : 0.10 ≤ a) :
    (p.T:ℝ)*p.toll K + K^(a-17*p.σ) ≤ K^(a-16*p.σ) := by
  have h := q.absorb hk (a-17*p.σ)
  rw [show a-17*p.σ+p.σ = a-16*p.σ by ring] at h
  linarith only [h,q.trial_cost hk ha (le_refl p.T),
    rpow_pos_of_pos (by linarith : 0 < K) (a-17*p.σ)]

lemma block_cost (hk : 2 ≤ K) (hr : 0.12 ≤ r) (ha : a ≤ r-p.σ) :
    1+K^(r-p.σ-p.σ)+K^(a-16*p.σ) ≤ K^(r-p.σ) := by
  have h := q.absorb hk (r-p.σ-p.σ)
  rw [sub_add_cancel] at h
  have h₁ := one_le_rpow (by linarith : 1 ≤ K)
    (by linarith only [q.sigma_small,hr] : 0 ≤ r-p.σ-p.σ)
  have h₂ := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ K)
    (by linarith only [ha,q.σ_pos] : a-16*p.σ ≤ r-p.σ-p.σ)
  linarith only [h,h₁,h₂]

end Checks

end LogRank.TangentBudget
