module
public import LogRank.TangentCoarse.Pull

/-!
# Dimension shrinkage and the degree budget along a search path
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m i k : ℕ} {a : ℝ}

lemma ratio_lt_levels {D : ℝ} (hd : 2 ≤ D) : ratio D < (2:ℝ)^levels D := by
  have hr : 1 ≤ ratio D := by unfold ratio rate; linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hl := (div_le_iff₀ h₂).mp (Nat.le_ceil (log (100*ratio D) / log 2))
  apply lt_of_lt_of_le (by linarith only [hr] : ratio D < 100*ratio D)
  rw [← log_le_log_iff (by linarith only [hr] : 0 < 100*ratio D) (by positivity),log_pow]
  rw [levels,Nat.cast_add]
  exact hl.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) h₂.le)

namespace Plan

def budget (p : Plan t) (k : ℕ) := p.D/(k:ℝ) + 0.001
def degree (p : Plan t) (k : ℕ) := p.m₀^(k^(t.A+16))

lemma room (p : Plan t) (hi : i ≤ levels p.D) (ha : 0.11 - 12*(i:ℝ)*p.σ ≤ a) :
    0.09 ≤ a := by
  have hh := (le_div_iff₀ (by positivity)).mp p.hσ'
  have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p.hσ.le
  linarith only [hs,hh,p.hσ,ha]

lemma realized (hi : 1 ≤ k) (h : p.K^(0.01:ℝ) ≤ p.K^(p.budget k)) :
    (k:ℝ) ≤ ratio p.D := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast hi
  have he := (rpow_le_rpow_left_iff (by linarith only [p.hk] : 1 < p.K)).mp h
  have hd : 0.009 ≤ p.D/(k:ℝ) := by
    unfold budget at he
    linarith only [he]
  unfold ratio rate
  linarith only [(le_div_iff₀ hk).mp hd,p.hd]

lemma divide (p : Plan t) (k : ℕ) (j : Index p.J) :
    p.budget k*(1/(j.val.val:ℝ))+0.0005 ≤ p.budget (k*j.val.val) := by
  rw [budget,budget,Nat.cast_mul,add_mul,
    show p.D/(k:ℝ)*(1/(j.val.val:ℝ)) = p.D/((k:ℝ)*(j.val.val:ℝ)) by ring]
  linarith only [inv_index j]

lemma shrink {d : ℝ} (q : p.Level m) (hd : 0 ≤ d)
    (hle : d ≤ p.K^(p.budget k)) (j : Index p.J) :
    p.markDim m d j ≤ p.K^(p.budget (k*j.val.val)) :=
  (q.space hd hle j).trans (rpow_le_rpow_of_exponent_le p.k1 (p.divide k j))

lemma degree_ge (p : Plan t) (hk : 1 ≤ k) : p.m₀ ≤ p.degree k :=
  le_self_pow₀ p.hm (pow_ne_zero _ (Nat.ne_of_gt hk))

lemma degree_bound (p : Plan t) (hk : (k:ℝ) ≤ ratio p.D) :
    (p.degree k:ℝ) ≤ p.cap := by
  rw [degree,Nat.cast_pow,cap,← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le p.m1 ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
  have h : t.A+16 ≤ p.capExp := by
    unfold capExp
    nlinarith only [t.hA]
  exact pow_le_pow_right₀ p.ratio_one h

lemma degree_step (p : Plan t) (k j : ℕ) :
    p.degree (k*j) = advance t.A (p.degree k) j := by
  simp only [degree,advance,mul_pow,pow_mul]

lemma advance_ge {A j : ℕ} (hm : 1 ≤ m) (hj : 2 ≤ j) :
    m ≤ advance A m j := le_self_pow₀ hm (pow_ne_zero _ (by omega))

lemma coefficient_le (p : Plan t) (hm : 1 ≤ m) (j : Index p.J) :
    p.coeff m j ≤ (advance t.A m j.val.val:ℝ)^(0.005:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj : (2:ℝ) ≤ j.val.val := by exact_mod_cast j.property
  have hj' : (2:ℝ)^12 ≤ (j.val.val:ℝ)^12 := pow_le_pow_left₀ (by norm_num) hj _
  rw [coeff,price,← pow_mul,advance,Nat.cast_pow]
  conv_lhs => rw [← rpow_natCast]
  conv_rhs => rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]
  refine rpow_le_rpow_of_exponent_le hm' ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,show t.A+16 = t.A+4+12 by omega,pow_add _ (t.A+4) 12]
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hj']

lemma coefficient_future (p : Plan t) (hm : 1 ≤ m) (j : Index p.J)
    (hl : advance t.A m j.val.val ≤ i) :
    (p.J:ℝ)*p.coeff m j ≤ (p.J:ℝ)*(i:ℝ)^(0.005:ℝ) :=
  mul_le_mul_of_nonneg_left ((p.coefficient_le hm j).trans
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) (by norm_num)))
    (Nat.cast_nonneg _)

structure PathChecks (p : Plan t) : Prop where
  cost : p.Costs
  levels : ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ ratio p.D → p.Level (p.degree k)

end Plan
end LogRank.TangentCoarse

