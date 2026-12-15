module
public import LogRank.BalanceWalk.Scalar
public import LogRank.BalanceWalk.Information

/-!
# Matching the square-root amplitudes by a function of the pair sum

The coefficient multiplier uses the two-letter insertion divergence. The
pointwise identity compares its value against the centered gradient at
each endpoint, including the exact entropy loss at that endpoint.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceWalk
open Entropy Entropy.Law Balance Finset Real
open scoped Classical
variable {M : Type} [Fintype M] [AddCommMonoid M] {N : ℕ} {L Z : ℝ}

def multiplier (θ : Law M) (N : ℕ) (Z : ℝ) (h : M) := exp (pairPotential θ N h / 2) / Z

lemma multiplier_nn (θ : Law M) (N : ℕ) (hz : 0 < Z) (h : M) :
    0 ≤ multiplier θ N Z h := div_nonneg (exp_pos _).le hz.le

variable {p μ θ : Law M}

lemma amplitude_eq (hz : 0 < Z) (hm : ∀ a, μ a = (p a)^2 * exp (field θ N a) / Z)
    (a b : M) :
    p a * p b * multiplier θ N Z (a+b) =
      √(μ a * μ b) * exp ((loss θ N a + loss θ N b + delta θ N a b)/2) := by
  have he : exp (field θ N a) * exp (field θ N b) *
      exp (loss θ N a + loss θ N b + delta θ N a b) = exp (pairPotential θ N (a+b)) := by
    rw [← exp_add,← exp_add,field_center,field_center,delta]
    congr 1
    ring
  apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg (p.nn _) (p.nn _)) (multiplier_nn _ _ hz _))
    (by positivity)).mp
  rw [multiplier,mul_pow,div_pow,square_exp,mul_pow (√_),sq_sqrt (mul_nonneg (μ.nn _) (μ.nn _)),
    square_exp,hm a,hm b,← he]
  ring

lemma amplitude_error (hn : 0 < N) (hl : 0 ≤ L) (hz : exp (-L/2) ≤ Z)
    (hm : ∀ a, μ a = (p a)^2 * exp (field (blend p μ) N a) / Z) (a b : M) :
    (√(μ a * μ b) - p a * p b * multiplier (blend p μ) N Z (a+b))^2 ≤
      blend p μ a * blend p μ b * (32 * phi (delta (blend p μ) N a b) +
        40 * exp L * (loss (blend p μ) N a + loss (blend p μ) N b)) := by
  let θ := blend p μ
  have hh : 0 ≤ θ a * θ b := mul_nonneg (θ.nn _) (θ.nn _)
  refine scalar_error hh (add_nonneg (loss_nn _ _ _) (loss_nn _ _ _)) hl ?_ ?_
    (amplitude_eq ((exp_pos _).trans_le hz) hm a b)
  · rw [sq_sqrt (mul_nonneg (μ.nn _) (μ.nn _))]
    exact (mul_le_mul (blend_right p μ a) (blend_right p μ b) (μ.nn _)
      (mul_nonneg zero_le_two (θ.nn a))).trans_eq (by ring)
  have hp : p a * p b ≤ 4 * (θ a * θ b) :=
    (mul_le_mul (blend_left p μ a) (blend_left p μ b) (p.nn _)
      (mul_nonneg zero_le_two (θ.nn a))).trans_eq (by ring)
  rcases hh.eq_or_lt with he|he
  · have hh' := le_antisymm (hp.trans_eq (by rw [← he,mul_zero])) (mul_nonneg (p.nn _) (p.nn _))
    rw [hh',zero_mul,zero_pow (by decide)]
    exact mul_nonneg (by positivity) hh
  exact amplitude_bound (mul_nonneg (p.nn _) (p.nn _)) he hp
    (pairPotential_le θ hn (pos_of_mul_pos_left he (θ.nn _))
      (pos_of_mul_pos_right he (θ.nn _))) hz

theorem comparison (hn : 0 < N) (hl : 0 ≤ L) (hz : exp (-L/2) ≤ Z)
    (hm : ∀ a, μ a = (p a)^2 * exp (field (blend p μ) N a) / Z) :
    (∑ a, ∑ b, (√(μ a * μ b) - p a * p b * multiplier (blend p μ) N Z (a+b))^2) ≤
      64 * (blend p μ).H / N + 80 * exp L * (blend p μ).E (loss (blend p μ) N) := by
  let θ := blend p μ
  let f (a b : M) := 32 * phi (delta θ N a b) + 40 * exp L * (loss θ N a + loss θ N b)
  refine le_trans (b := θ.E (fun a => θ.E (f a))) ?_ ?_
  · unfold E
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_assoc]
    exact amplitude_error hn hl hz hm a b
  change _ ≤ 64 * θ.H / N + 80 * exp L * θ.E (loss θ N)
  simp only [f,E_add,E_mul_left,E_const]
  exact (add_le_add (mul_le_mul_of_nonneg_left (additivity θ hn)
    (show (0:ℝ) ≤ 32 by norm_num)) le_rfl).trans_eq (by ring)

end LogRank.BalanceWalk
