module
public import LogRank.TangentStates.Plan

/-! Logarithmic parameters for the large auxiliary space comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D L s t E : ℝ} {m : ℕ}

def copies (s : ℝ) := ⌈exp (500*s)⌉₊
def scales (L s : ℝ) := ⌈L / (10^5*s)⌉₊

structure Bounds (D L s t E : ℝ) (m : ℕ) : Prop where
  dimension : 1 ≤ D
  large : 10^6 ≤ L
  scale : 1/2 ≤ s
  aux : 1 ≤ m
  degree : log (2*(m:ℝ)) ≤ s
  price : 10^7 * D * s = E
  ambient : 10^4 * E ≤ L
  threshold : 10^4 * E ≤ t

lemma two_log : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hh
    linarith
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma exponent_large (h : 1 ≤ D) : 10^13 * (D+1)^2 ≤ exponent D := by
  unfold exponent
  rw [mul_pow]
  have hu := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ D+1) (by decide : 2 ≤ 6)
  exact mul_le_mul (by norm_num) hu (sq_nonneg _) (by positivity)

lemma bounds {k M : ℝ} (hd : 1 ≤ D) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hl : exponent D ≤ log k) (h₁ : (2*(m:ℝ))^(exponent D) ≤ M)
    (h₂ : M ≤ k^(4*(D+1))) :
    let s := log M / exponent D
    Bounds D (log k) s (log M) (10^7 * D * s) m := by
  intro s
  have ha := exponent_large hd
  have hd' : 0 < D := by linarith
  have hA : 0 < exponent D := by unfold exponent; positivity
  have hM : 0 < M := lt_of_lt_of_le (by positivity) h₁
  have ht : log M = exponent D * s := (mul_div_cancel₀ _ hA.ne').symm
  have h₃ : log (2*(m:ℝ)) ≤ s := by
    have h := log_le_log (by positivity) h₁
    rw [log_rpow (by positivity),ht] at h
    exact le_of_mul_le_mul_left h hA
  have hs : 1/2 ≤ s :=
    two_log.1.trans ((log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ 2*m by linarith [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr hm])).trans h₃)
  have h₄ : 4*(D+1) * (10^4*(10^7*D*s)) ≤ log M := by
    have hv : 4*(D+1)*(10^4*(10^7*D)) ≤ exponent D := by nlinarith [sq_nonneg D]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ s)]
  have hu := log_le_log hM h₂
  rw [log_rpow (by linarith)] at hu
  refine ⟨hd,?_,hs,hm,h₃,rfl,le_of_mul_le_mul_left (h₄.trans hu) (by positivity),?_⟩
  · nlinarith only [hl,ha,hd,sq_nonneg D]
  · have hs' : 0 < s := by linarith
    exact (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 4*(D+1) by linarith)).trans h₄

namespace Bounds

variable (h : Bounds D L s t E m)
include h

lemma pos : 0 < s := by linarith [h.scale]

lemma lower : 10^7*s ≤ E := by
  rw [← h.price]
  nlinarith only [mul_le_mul_of_nonneg_right h.dimension h.pos.le]

lemma lpos : 0 < L := by linarith [h.large]

lemma epos : 0 < E := by linarith [h.lower,h.pos]

lemma dim_le : D ≤ L := by
  nlinarith only [h.price, h.ambient,mul_le_mul_of_nonneg_left h.scale
    (show 0 ≤ D by linarith [h.dimension]),h.dimension]

end Bounds
end LogRank.TangentStates
