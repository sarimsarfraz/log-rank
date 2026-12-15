module
public import LogRank.TangentOptimize.Resources

/-! A uniform likelihood and dimension budget for every prefix of the optimizer. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Resources
variable {J n : ℕ} {L s H R K D β α σ : ℝ}
  (p : Resources J L s H R K D β α σ n)
include p
local notation "N" => optSize K D J L s β σ
local notation "M" => magnitude J L s

lemma logbin : log (binCost H R β) ≤ N^50 := by
  have hh := p.tariff.hp
  have hr := p.tariff.rp
  have hb := p.precision
  have hr' : 1 ≤ R := p.tariff.h_one.trans p.tariff.hr
  have hv : 1 ≤ (2*H*R)^2/β :=
    (one_le_div hb).mpr ((by linarith only [p.precision'] : β ≤ 1).trans
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) p.tariff.h_one) hr')))
  rw [binCost]
  refine (log_le_log (by positivity) (show (2*H*R)^2/β+1 ≤ 2*((2*H*R)^2/β) by linarith)).trans ?_
  rw [log_mul (by norm_num) (by positivity),div_eq_mul_one_div,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) hr.ne',
    log_mul (by norm_num) hh.ne']
  push_cast
  have h₂ := log_bound p.two (by norm_num)
  exact ((h₂.add ((p.two.mul ((h₂.add p.logh).add p.logr)).add p.blim)).inc (by decide)).le

lemma bin_price : log (binCost H R β) ≤ K^(α+σ) := by
  have hh := p.tariff.hp
  have hr := p.tariff.rp
  have hb := p.precision
  exact ((log_le_sub_one_of_pos (by unfold binCost; positivity : 0 < binCost H R β)).trans
    (sub_le_self _ zero_le_one)).trans
    ((p.margin.cost (by unfold binCost; positivity) p.logbin).trans
      (Real.rpow_le_rpow_of_exponent_le p.margin.k1 (by linarith only [p.rate])))

lemma ceil_price : 3*(attempts J H : ℝ) ≤ 24*H^2 := by
  unfold attempts
  push_cast
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*H^2),p.tariff.hj,
    p.tariff.h_one,le_self_pow₀ p.tariff.h_one (by decide : 2 ≠ 0)]

lemma logattempts : log (3*(attempts J H : ℝ)) ≤ N^50 := by
  have h : (0:ℝ) < attempts J H := by
    unfold attempts
    push_cast
    linarith only [p.tariff.jp,Nat.cast_nonneg (α := ℝ) ⌈4*H^2⌉₊]
  refine (log_le_log (by positivity) p.ceil_price).trans ?_
  rw [log_mul (by norm_num) (pow_ne_zero 2 p.tariff.hp.ne'),log_pow]
  push_cast
  have h₀ := number p.large (by norm_num : (0:ℝ) ≤ 24) (by norm_num)
  exact (((log_bound h₀ (by norm_num)).add (p.two.mul p.logh)).inc (by decide)).le

lemma full_price : budget K α σ (attempts J H) ≤ K^(α+2*σ) := by
  have h : (0:ℝ) < attempts J H := by
    unfold attempts
    push_cast
    linarith only [p.tariff.jp,Nat.cast_nonneg (α := ℝ) ⌈4*H^2⌉₊]
  have hh := p.margin.cost (by positivity) p.logattempts
  rw [budget,show α+2*σ=σ+(α+σ) by ring, Real.rpow_add p.margin.kp σ (α+σ),
    ← mul_assoc,mul_comm (attempts J H : ℝ)]
  exact mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos p.margin.kp _).le

lemma dimension : (J:ℝ)*(2*K^(3*D)) ≤ K^(4*D) := by
  have hj : 2*(J:ℝ) ≤ K := by
    have he := (p.two.mul p.jlim).end_le (by unfold threshold; omega) p.room
    linarith only [he,log_le_sub_one_of_pos p.margin.kp]
  rw [show 4*D=D+3*D by ring,Real.rpow_add p.margin.kp D (3*D),← mul_assoc,mul_comm (J:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos p.margin.kp _).le
  exact hj.trans (Real.self_le_rpow_of_one_le p.margin.k1 p.dim)

end Resources

end LogRank.TangentOptimize
