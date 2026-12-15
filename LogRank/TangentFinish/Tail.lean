module
public import LogRank.TangentFinish.Samples

/-! The full norm on the exceptional set fits inside the moment allowance. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

namespace Room
variable (g : Room k q)
include g

lemma moment_error (hn : (n:ℝ) ≤ q) :
    ((2*q^2)^n)^2 * exp (-(q^9998)) ≤ 1 := by
  have hp := g.pos
  have h₁ : 0 < 2 * q^2 := by positivity
  have h₂ := log_le_self h₁.le
  have h₃ : (n:ℝ) * log (2*q^2) ≤ q * (2*q^2) :=
    (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      (mul_le_mul_of_nonneg_right hn h₁.le)
  rw [← log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp,log_one,Nat.cast_ofNat]
  have h₄ : 4*q^3 ≤ q^9998 := by
    apply le_trans _ (g.mono (by decide : 4 ≤ 9998))
    apply le_trans _ (g.next 3)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith only [h₃,h₄]

end Room

lemma transport_moment (g : Room k q) {a c : ℝ} (ha : 1 ≤ a) (hc : 2*a ≤ exp c)
    (hn : (n:ℝ) ≤ q) (hn' : 1 ≤ n) : (a^n)^2 + ((2*q^2)^n)^2 * exp (-(q^9998)) ≤
      exp (2*(n*c)) := by
  have hp := zero_lt_one.trans_le ha
  have h₁ : 1 ≤ (a^n)^2 := one_le_pow₀ (one_le_pow₀ ha)
  have h₂ : 2 ≤ (2:ℝ)^n := le_self_pow₀ (by norm_num) (by omega)
  calc
    _ ≤ (a^n)^2 + 1 := add_le_add le_rfl (g.moment_error hn)
    _ ≤ (2*a^n)^2 := by nlinarith only [h₁]
    _ ≤ ((2*a)^n)^2 := by rw [mul_pow (2:ℝ) a n]; gcongr
    _ ≤ ((exp c)^n)^2 := by gcongr
    _ = _ := by rw [← exp_nat_mul,← exp_nat_mul,Nat.cast_ofNat]
end LogRank.TangentArity.Cut
