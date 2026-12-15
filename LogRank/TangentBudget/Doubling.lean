module

public import LogRank.TangentBudget.Factors

/-!
# Enough blocks for doubling to beat coefficient growth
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

lemma log_two_lower : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at h
  linarith

lemma log_two_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma log_ceil_cube {x : ℝ} (hx : 1 ≤ x) : log ⌈x^3⌉₊ ≤ 1+3*x := by
  have hp := zero_lt_one.trans_le hx
  have hx' : 1 ≤ x^3 := one_le_pow₀ hx
  have he := Nat.le_ceil (x^3)
  have hh : (⌈x^3⌉₊:ℝ) ≤ 2*x^3 := by
    linarith only [hx',Nat.ceil_lt_add_one (by positivity : 0 ≤ x^3)]
  refine (log_le_log (by linarith : 0 < (⌈x^3⌉₊:ℝ)) hh).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos hp,log_two_upper]

lemma cube_room {x : ℝ} (hx : 64 ≤ x) :
    3+x + x*(5*x) < (⌈x^3⌉₊:ℝ) * log 2 := by
  have hs : x ≤ x^2 := le_self_pow₀ (by linarith) (by decide)
  have he : 64*x^2 ≤ x^3 := by rw [pow_succ]; nlinarith
  nlinarith only [hx,hs,he,Nat.le_ceil (x^3),
    mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) ⌈x^3⌉₊)]

namespace Rates
variable (c : Rates) (q : Regime)

lemma grade_radius : (q.grade:ℝ) ≤ c.radius q := by
  unfold radius
  linarith only [c.h_mod.cost.nn q,c.G_mod.cost.nn q]

lemma height_log : log (c.height q) ≤ 5*c.radius q := by
  have hs : 1 ≤ (c.N q:ℝ)*c.h q*c.G q^2 :=
    ((c.N_mod.mul c.h_mod).mul (c.G_mod.pow 2)).ge q
  have ht : c.height q ≤ 2*((c.N q:ℝ)*c.h q*c.G q^2) := by
    unfold height
    linarith only [hs]
  refine (log_le_log (c.height_mod.pos q) ht).trans ?_
  have hn := c.N_mod.pos q
  have hh := c.h_mod.pos q
  have hg := c.G_mod.pos q
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  have he : log (c.N q) ≤ 1+3*c.radius q := log_ceil_cube (by linarith [c.radius_ge q])
  unfold radius at he ⊢
  linarith only [he,log_two_upper,Nat.cast_nonneg (α := ℝ) q.grade,
    c.h_mod.cost.nn q,c.G_mod.cost.nn q]

theorem stop : 2*c.H q < (2:ℝ)^c.N q * (1/2) := by
  suffices 4*c.H q < (2:ℝ)^c.N q by linarith
  have hh := c.H_mod.pos q
  have hl := Regime.label_mod.pos q
  have hr := c.height_mod.pos q
  rw [← log_lt_log_iff (by positivity) (by positivity),H,
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow]
  refine lt_of_le_of_lt ?_ (cube_room (c.radius_ge q))
  have he : log q.label ≤ c.radius q := by
    refine (log_le_sub_one_of_pos hl).trans ?_
    unfold Regime.label
    linarith only [c.grade_radius q]
  have hl' : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_upper]
  linarith only [hl',he,log_two_upper,
    mul_le_mul (c.grade_radius q) (c.height_log q) (c.height_mod.cost.nn q)
      (c.radius_poly.nn q)]

end Rates

end LogRank.TangentBudget
