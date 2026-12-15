module

public import LogRank.TangentBudget.Factors

/-!
# Uniform precision and rank budgets for every possible trial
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
variable (c : Rates) (q : Regime)

/-- A bound on the work exponent independent of the degree returned by search. -/
def load := (c.size q + log (c.last q) + c.gap q + log (2*c.fine q)) ^ c.U

/-- The logarithmic size used in the tangent's compression rank estimate. -/
def capacity :=
  2 + 5*q.width + 1/rate + (log (2*c.last q) + c.load q) + log (2+log q.K)

lemma load_poly : Poly c.load :=
  (((c.size_poly.add c.last_mod.cost).add c.gap_poly).add
    ((Moderate.cnst (by norm_num)).mul c.fine_mod).cost).pow c.U

lemma capacity_poly : Poly c.capacity :=
  ((((Poly.cnst (by norm_num)).add ((Poly.cnst (by norm_num)).mul Regime.width_poly)).add
    (Poly.cnst (by norm_num [rate]))).add
      (((Moderate.cnst (by norm_num)).mul c.last_mod).cost.add c.load_poly)).add Poly.loglog

lemma search :
    ∀ᶠ q in large, (c.size q + log (c.first q) + 1/(c.gap q)⁻¹)^c.U ≤ log q.K := by
  simp only [div_inv_eq_mul,one_mul]
  exact (((c.size_poly.add c.first_mod.cost).add c.gap_poly).pow c.U).room

lemma work_le {m : ℕ} (hm : (c.plan q).possible c.B m) :
    TangentCoarse.work q.K q.width (c.delta q) (c.gap q)⁻¹ m (c.fine q)⁻¹ ^ c.U ≤
      c.load q := by
  have h₁ : (1:ℝ) ≤ m := (c.first_mod.ge q).trans (Nat.cast_le.mpr hm.1)
  have h₂ : (m:ℝ) ≤ c.last q := hm.2
  have h₃ := log_nonneg (show 1 ≤ 2*c.fine q by linarith [c.fine_mod.ge q])
  unfold TangentCoarse.work load
  rw [div_inv_eq_mul,div_inv_eq_mul,one_mul]
  exact pow_le_pow_left₀ (add_nonneg (add_nonneg
    (add_nonneg (c.size_poly.nn q) (log_nonneg h₁)) (c.gap_poly.nn q)) h₃)
    (by unfold size; gcongr) _

lemma trial :
    ∀ᶠ q in large, ∀ m, (c.plan q).possible c.B m →
      TangentCoarse.work q.K q.width (c.delta q) (c.gap q)⁻¹ m (c.fine q)⁻¹ ^ c.U ≤
        log q.K := by
  filter_upwards [c.load_poly.room] with q hq m hm
  exact (c.work_le q hm).trans hq

lemma size_bounds {m : ℕ} (hm : (c.plan q).possible c.B m) {ε' : ℝ}
    (he : exp (-(TangentCoarse.work q.K q.width (c.delta q) (c.gap q)⁻¹ m
      (c.fine q)⁻¹ ^ c.U)) ≤ ε') (he' : ε' ≤ (c.fine q)⁻¹) :
    0 ≤ TangentQuantum.size q.K (5*q.width) rate m 1 ε' ∧
      TangentQuantum.size q.K (5*q.width) rate m 1 ε' ≤ c.capacity q := by
  have h₁ : (1:ℝ) ≤ m := (c.first_mod.ge q).trans (Nat.cast_le.mpr hm.1)
  have h₂ : (m:ℝ) ≤ c.last q := hm.2
  have h₃ := (exp_pos _).trans_le he
  have h₄ := he'.trans (inv_le_one_of_one_le₀ (c.fine_mod.ge q))
  have h₅ := (le_log_iff_exp_le h₃).mpr he
  have h₆ : log (2*(m:ℝ)) ≤ log (2*c.last q) := log_le_log (by linarith) (by linarith)
  unfold TangentQuantum.size capacity
  rw [mul_one]
  constructor
  · have hw := Regime.width_poly.nn q
    have hlog := log_nonneg ((le_div_iff₀ h₃).mpr (by linarith) : 1 ≤ 2*m/ε')
    have h := q.loglog_nn
    unfold rate
    linarith only [hlog,h,hw]
  rw [log_div (by positivity) h₃.ne']
  linarith only [c.work_le q hm,h₅,h₆]

lemma rank (L : ℕ) :
    ∀ᶠ q in large, ∀ m, (c.plan q).possible c.B m → ∀ ε' : ℝ,
      exp (-(TangentCoarse.work q.K q.width (c.delta q) (c.gap q)⁻¹ m
        (c.fine q)⁻¹ ^ c.U)) ≤ ε' → ε' ≤ (c.fine q)⁻¹ →
      (c.N q:ℝ)*c.T q*TangentQuantum.rankCost q.K (5*q.width) rate m ε' L ≤
        q.K^(rate/2) := by
  have hf := (c.N_mod.mul c.T_mod).mul (c.capacity_poly.pow L).exponential
  filter_upwards [hf.room (by norm_num [rate] : 0 < rate/2)] with q hq m hm ε' he he'
  obtain ⟨hn,ht⟩ := c.size_bounds q hm he he'
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (pow_le_pow_left₀ hn ht L))
    (by positivity)).trans hq

end Rates

end LogRank.TangentBudget
