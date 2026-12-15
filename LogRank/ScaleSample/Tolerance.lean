module

public import LogRank.ScaleSample.Levels

/-!
# One tolerance achieving the transfer margin at every level
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

def cost : ℝ := 10^92

def penalty (D e ξ : ℝ) := (D+1)*(1+1/ξ)/e

def tolerance (D R e ξ τ : ℝ) :=
  τ*(τ/R)^ξ*exp (-cost * penalty D e ξ)

lemma cost_pos : 0 < cost := by norm_num [cost]

namespace Sizes

variable {D R e ξ τ m : ℝ}

lemma penalty_lb (h : Sizes D R e ξ τ m) : 1 ≤ penalty D e ξ := by
  rw [penalty,one_le_div h.prob]
  exact h.prob_le.trans (one_le_mul_of_one_le_of_one_le (by linarith only [h.dim])
    h.exponent_lb)

lemma penalty_ub (h : Sizes D R e ξ τ m) : penalty D e ξ ≤ m^3 := by
  have hp : 0 ≤ D + 1 := by linarith only [h.dim]
  have h₁ := zero_le_one.trans h.exponent_lb
  have h₂ := h.mp
  have h₃ := h.prob
  rw [penalty,div_eq_mul_one_div,pow_succ,sq]
  exact mul_le_mul (mul_le_mul h.dim_le h.exponent h₁ h₂.le) h.inv (by positivity) (by positivity)

lemma rate_nn (h : Sizes D R e ξ τ m) : 0 ≤ rate (bits ξ) D (e/8) := by
  have h₁ : 0 ≤ D := by linarith only [h.dim]
  have h₂ := h.prob
  unfold rate
  positivity

lemma rate_ub (h : Sizes D R e ξ τ m) :
    rate (bits ξ) D (e/8) ≤ 10^12*penalty D e ξ := by
  have he := h.prob
  have hh : 8*10^6*(2+(bits ξ : ℝ)) ≤ 10^12*(1+1/ξ) := by
    linarith only [bits_upper h.expo,h.exponent_lb]
  have hd : 0 ≤ D+1 := by linarith only [h.dim]
  rw [rate,penalty,← mul_div_assoc,div_le_div_iff₀ (by positivity) he]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hd) he.le]

lemma margin_base (h : Sizes D R e ξ τ m) :
    100 * exp (-cost * penalty D e ξ) ≤ precision (rate (bits ξ) D (e/8)) := by
  refine (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp 100] : (100:ℝ) ≤ exp 100) (exp_pos _).le).trans ?_
  rw [← exp_add,precision,exp_le_exp,cost]
  linarith only [h.penalty_lb,h.rate_ub]

lemma tol_pos (h : Sizes D R e ξ τ m) : 0 < tolerance D R e ξ τ := by
  have hr := h.rp
  have ht := h.signal
  unfold tolerance
  positivity

lemma margin (h : Sizes D R e ξ τ m) (j : ℕ) (hj : j ≤ layers R ξ τ) :
    100 * tolerance D R e ξ τ * step ξ ^ j ≤
      levelScore τ (step ξ) j * precision (rate (bits ξ) D (e/8)) := by
  have ht := h.signal
  have hp := gap_pos
  have hs := step_pos ξ
  have hh := (mul_le_of_le_one_right (mul_pos (by norm_num : (0:ℝ) < 100)
    (exp_pos (-cost * penalty D e ξ))).le (h.loss hj)).trans h.margin_base
  rw [levelScore,div_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ τ * (step ξ ^ j / gap ^ j)))
  unfold tolerance
  field_simp

lemma tol_bound (h : Sizes D R e ξ τ m) :
    tolerance D R e ξ τ ≤ precision (rate (bits ξ) D (e/8)) ∧
    tolerance D R e ξ τ ≤ τ/100 := by
  have hm := h.margin 0 (Nat.zero_le _)
  rw [pow_zero,mul_one,levelScore,pow_zero,mul_one] at hm
  have h₁ := hm.trans (mul_le_of_le_one_left (precision_pos _).le h.signal_le)
  have h₂ := hm.trans (mul_le_of_le_one_right h.signal.le (precision_le h.rate_nn))
  constructor <;> linarith only [h₁,h₂,h.tol_pos]

end Sizes
end TransferSize
end LogRank.ScaleTransfer.Coord
