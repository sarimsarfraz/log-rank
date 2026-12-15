module
public import LogRank.ParkWeights.Fiber
public import LogRank.DyadicSquare.Weighted

/-! Arbitrary signed pair weights and a probability law testing the output fiber. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Weights
open Entropy Entropy.Law Finset Real
open scoped Classical

open LogRank.Dyadic

variable {G : Type} [AddCommGroup G] [Fintype G]

def array (μ : Law G) (u : G → G → ℝ) (a b : G) := √(μ a * μ b) * u a b

def value (w : Law G) (N : ℕ) (μ ν : Law G) (u : G → G → ℝ) :=
  ∑ a, ∑ c, u a c * √(ν (a+c) * μ a * μ c) * k w N a c

omit [AddCommGroup G] in
theorem array_norm (μ : Law G) (u : G → G → ℝ) :
    (∑ a, ∑ c, array μ u a c ^ 2) = (μ.pair μ).E (fun t => u t.1 t.2 ^ 2) := by
  rw [E_pair]
  simp only [E,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [array,mul_pow,sq_sqrt (mul_nonneg (μ.nn _) (μ.nn _)),mul_assoc]

theorem value_eq (w : Law G) (N : ℕ) (μ ν : Law G) (u : G → G → ℝ) :
    value w N μ ν u = ∑ h, √(ν h) * ∑ a, k w N a (h-a) * array μ u a (h-a) := by
  rw [value,← sum_splits (fun a c => u a c * √(ν (a+c) * μ a * μ c) * k w N a c)]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [add_sub_cancel,mul_assoc (ν h),Real.sqrt_mul (ν.nn _),array]
  ring

omit [AddCommGroup G] in
theorem test (ν : Law G) (f : G → ℝ) :
    (∑ h, √(ν h) * f h)^2 ≤ ∑ h, f h ^ 2 := by
  refine (sum_mul_sq_le_sq_mul_sq univ (fun h => √(ν h)) f).trans_eq ?_
  simp only [sq_sqrt (ν.nn _),ν.total,one_mul]

variable {w : Law G} {N : ℕ} {S : Finset G} {b : ℕ → ℝ} {R : ℝ}

/-- A normalized test and arbitrary real pair weights. The support
assumption only concerns pairs carrying a nonzero summand. -/
theorem masked (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hl : LossOn w N S b) (hr : ∀ a ∈ S, ∀ c ∈ S, D w (a+c) ≤ R)
    (μ ν : Law G) (u : G → G → ℝ)
    (hs : ∀ a c, 0 < μ a → 0 < μ c → u a c ≠ 0 → a ∈ S ∧ c ∈ S) :
    value w N μ ν u ^ 2 ≤ factor N b R * (μ.pair μ).E (fun t => u t.1 t.2 ^ 2) := by
  have he : ∀ a c, array μ u a c ≠ 0 → a ∈ S ∧ c ∈ S := by
    intro a c h
    rcases (μ.nn a).eq_or_lt with ha|ha
    · simp [array,← ha] at h
    rcases (μ.nn c).eq_or_lt with hc|hc
    · simp [array,← hc] at h
    exact hs a c ha hc (fun hz => h (by rw [array,hz,mul_zero]))
  rw [value_eq,← array_norm]
  exact (test ν _).trans (weighted_masked (restricted_uniform hb hw hn hl hr) _ he)

end LogRank.Park.Weights
