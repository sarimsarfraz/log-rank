module
public import LogRank.TangentCoarse.Penalty

/-!
# Arity-dependent prices within the global degree budget
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t} {k m : ℕ}

lemma copies_ge_m (hm : 1 ≤ m) : (m:ℝ) ≤ (copiesAt m:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := rpow_le_rpow_of_exponent_le hm' (by norm_num : (1:ℝ) ≤ 1.02)
  rw [rpow_one] at hh
  exact hh.trans (Nat.le_ceil _)

lemma copies_le_sq (hm : 1 ≤ m) : (copiesAt m:ℝ) ≤ (m:ℝ)^2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [← Nat.cast_pow,Nat.cast_le]
  refine Nat.ceil_le.mpr ?_
  rw [Nat.cast_pow,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hm' (by norm_num)

namespace Plan

lemma arity_cost (p : Plan t) : (p.J:ℝ) ≤ ratio p.D^(t.B+1) := by
  rw [pow_succ]
  have h := one_le_pow₀ p.ratio_one (n := t.B)
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by
    linarith only [h,mul_le_mul_of_nonneg_left p.ratio_two (zero_le_one.trans h)])

lemma coeff_budget (p : Plan t) (hk : (k:ℝ) ≤ ratio p.D) (j : Index p.J) :
    p.coeff (p.degree k) j ≤ p.cap := by
  have hj : (j.val.val:ℝ) ≤ ratio p.D^(t.B+1) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ j.val.isLt)).trans p.arity_cost
  have hr : (6:ℝ) ≤ ratio p.D^2 := by
    have hh : 3 ≤ ratio p.D := by unfold ratio rate; linarith only [p.hd]
    nlinarith only [hh]
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) hk (t.A+16)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hj (t.A+4)
  have h₃ : (k:ℝ)^(t.A+16) * (j.val.val:ℝ)^(t.A+4) * 6 ≤ ratio p.D^p.capExp := by
    refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (pow_nonneg
      (zero_le_one.trans p.ratio_one) _)) hr (by norm_num) ?_).trans ?_
    · exact mul_nonneg (pow_nonneg (zero_le_one.trans p.ratio_one) _)
        (pow_nonneg (pow_nonneg (zero_le_one.trans p.ratio_one) _) _)
    rw [← pow_mul,← pow_add,← pow_add]
    apply pow_le_pow_right₀ p.ratio_one
    unfold capExp
    nlinarith only [t.hA,t.hB]
  rw [coeff,price,degree,Nat.cast_pow,← pow_mul,← pow_mul,cap,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le p.m1 (by push_cast; rwa [mul_assoc] at h₃)

lemma price_budget (p : Plan t) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ ratio p.D)
    (j : Index p.J) : p.price (p.degree k) j ≤ p.cap :=
  (le_self_pow₀ (p.price_ge (p.hm.trans (p.degree_ge hk)) j) (by decide : 6 ≠ 0)).trans
    (p.coeff_budget hk' j)

lemma ticket (p : Plan t) (hm : 3 ≤ (m:ℝ)) (j : Index p.J) :
    3*(copiesAt m:ℝ)^(j.val.val^t.A) ≤ p.price m j := by
  have hm₁ : 1 ≤ (m:ℝ) := by linarith
  have hj := j.property
  have h₁ := one_le_pow₀ (by omega : 1 ≤ j.val.val) (n := t.A)
  have h₂ : 3 ≤ j.val.val^4 := by
    exact le_trans (by decide : 3 ≤ (2:ℕ)^4) (Nat.pow_le_pow_left hj _)
  have hh : 2*j.val.val^t.A + 1 ≤ j.val.val^(t.A+4) := by
    rw [pow_add]
    exact le_trans (by omega : 2*j.val.val^t.A + 1 ≤ j.val.val^t.A*3)
      (Nat.mul_le_mul_left _ h₂)
  refine (mul_le_mul hm (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (copies_le_sq (by exact_mod_cast hm₁ : 1 ≤ m)) _) (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,mul_comm,← pow_succ]
  exact pow_le_pow_right₀ hm₁ hh

def maxCopies (p : Plan t) := 2*(⌈(p.cap^2)^(ratio p.D^t.B)⌉₊:ℝ)

lemma max_copies (p : Plan t) (hm : 1 ≤ m) (hm' : (m:ℝ) ≤ p.cap) :
    (p.Q m:ℝ) ≤ p.maxCopies := by
  rw [Q,Nat.cast_mul,Nat.cast_ofNat,maxCopies]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.ceil_mono ?_)) (by norm_num)
  exact rpow_le_rpow (Nat.cast_nonneg _)
    ((copies_le_sq hm).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' _))
    (pow_nonneg (zero_le_one.trans p.ratio_one) _)

lemma maxCopies_ge (p : Plan t) : 1 ≤ p.maxCopies := by
  have h := one_le_rpow (one_le_pow₀ p.cap_one (n := 2))
    (pow_nonneg (zero_le_one.trans p.ratio_one) t.B)
  unfold maxCopies
  linarith only [h.trans (Nat.le_ceil _)]

end Plan

namespace Factor

lemma maxCopies : Moderate (fun p : Plan t => p.maxCopies) :=
  (cnst _ (by norm_num : (1:ℝ) ≤ 2)).mul
    (((cap.pow 2).rpow (Poly.plan_ratio.small.big.pow t.B)).ceil)

lemma power_size : Poly (trialBase t) (fun p => regSize p.D p.maxCopies p.σ) := by
  have c₁ := cnst (trialBase t) (a := 1) le_rfl
  have c₂ := cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 2)
  have h₁ := c₂.add (maxCopies.add c₂)
  have h₂ := c₂.mul ((maxCopies.add c₁).mul dim.big)
  exact (((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 2)).add h₁.cost).add h₂.cost).add Poly.sigma

lemma inverse_size : Poly (trialBase t) (fun p => 2+p.D/rate+log (p.cap^2)) :=
  Poly.plan_ratio.small.big.add (cap.pow 2).cost

lemma inverse_threshold : Poly (seedBase t) (fun p => 2+p.D/rate+log (2+log p.K)) :=
  Poly.plan_ratio.small.add Poly.loglog

end Factor
end LogRank.TangentCoarse

