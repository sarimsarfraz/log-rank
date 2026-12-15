module

public import LogRank.TangentBudget.Spec

/-!
# Polynomial thresholds in the log of the main parameter
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter

/-- The dimension exponent is at least two even when the physical space is tiny. -/
structure Regime where
  K : ℝ
  D : ℕ
  two : 2 ≤ K
  dim : 2 ≤ D

namespace Regime
variable (q : Regime)

lemma one : 1 ≤ q.K := by linarith [q.two]
lemma pos : 0 < q.K := zero_lt_one.trans_le q.one
lemma cast : (2:ℝ) ≤ q.D := by exact_mod_cast q.dim
lemma log_nn : 0 ≤ log q.K := log_nonneg q.one
lemma loglog_nn : 0 ≤ log (2+log q.K) := log_nonneg (by linarith [q.log_nn])

def size : ℝ := (2+(q.D:ℝ)) + log (2+log q.K)

lemma size_ge : 4 ≤ q.size := by unfold size; linarith [q.loglog_nn,q.cast]
lemma size_one : 1 ≤ q.size := by linarith [q.size_ge]

lemma reach {i j : ℕ} (h : i ≤ j) (hb : (2+(q.D:ℝ))^j ≤ log q.K) :
    (2+(q.D:ℝ))^i ≤ log q.K :=
  (pow_le_pow_right₀ (by linarith [q.cast]) h).trans hb

end Regime

/-- A property holds for all inputs above one uniform polynomial threshold. -/
def large : Filter Regime where
  sets := {S | ∃ n : ℕ, ∀ q : Regime, (2+(q.D:ℝ))^n ≤ log q.K → q ∈ S}
  univ_sets := ⟨0,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨n,h⟩ hs
    exact ⟨n,fun q hq => hs (h q hq)⟩
  inter_sets := by
    rintro _ _ ⟨n,h⟩ ⟨m,g⟩
    exact ⟨n+m,fun q hq =>
      ⟨h q (q.reach (Nat.le_add_right _ _) hq),g q (q.reach (Nat.le_add_left _ _) hq)⟩⟩

lemma large_iff {P : Regime → Prop} :
    (∀ᶠ q in large, P q) ↔ ∃ n : ℕ, ∀ q : Regime, (2+(q.D:ℝ))^n ≤ log q.K → P q := Iff.rfl

lemma large_dim (n : ℕ) : ∀ᶠ q in large, (2+(q.D:ℝ))^n ≤ log q.K :=
  large_iff.mpr ⟨n,fun _ h => h⟩

lemma large_const (c : ℝ) : ∀ᶠ q in large, c ≤ log q.K := by
  refine (large_dim ⌈c⌉₊).mono fun q hq => (Nat.le_ceil c).trans ?_
  have ht : (⌈c⌉₊:ℝ) ≤ (2:ℝ)^⌈c⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact ht.trans ((pow_le_pow_left₀ (by norm_num) (by simp) _).trans hq)

lemma large_loglog (n : ℕ) : ∀ᶠ q in large, (2*log (2+log q.K))^n ≤ log q.K := by
  let f := ((n*2).factorial:ℝ)
  have hf : 0 < f := Nat.cast_pos.mpr (Nat.factorial_pos _)
  filter_upwards [large_const 2,large_const (((2:ℝ)^n)^2 * 2*f)] with q hq h
  let z := log (2+log q.K)
  have hz : 0 ≤ z := q.loglog_nn
  have he := pow_div_factorial_le_exp z hz (n*2)
  rw [pow_mul,show exp z = 2+log q.K from exp_log (by linarith)] at he
  have he' : (z^n)^2 ≤ (2+log q.K)*f := (div_le_iff₀ hf).mp he
  apply le_of_sq_le_sq _ q.log_nn
  calc
    _ = ((2:ℝ)^n)^2 * (z^n)^2 := by rw [mul_pow,mul_pow]
    _ ≤ ((2:ℝ)^n)^2 * (2*log q.K*f) := by gcongr; exact he'.trans (by gcongr; linarith)
    _ = (((2:ℝ)^n)^2 * 2*f) * log q.K := by ring
    _ ≤ _ := by rw [sq (log _)]; exact mul_le_mul_of_nonneg_right h q.log_nn

/-- The log-log term may be included freely in polynomial parameter bounds. -/
lemma large_size (n : ℕ) : ∀ᶠ q in large, q.size^n ≤ log q.K := by
  filter_upwards [large_dim (2*n),large_loglog n] with q hd hl
  unfold Regime.size
  rcases le_total (2+(q.D:ℝ)) (log (2+log q.K)) with h|h
  · exact (pow_le_pow_left₀ (by linarith [q.cast]) (by linarith) n).trans hl
  rw [pow_mul] at hd
  exact (pow_le_pow_left₀ (by linarith [q.cast,q.loglog_nn]) (by nlinarith [q.cast]) n).trans hd

end LogRank.TangentBudget
