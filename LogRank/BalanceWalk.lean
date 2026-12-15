module
public import LogRank.BalanceWalk.Scale

/-!
# Approximate square-root factorization for a balanced law

The first theorem certifies the lower bound on the mean field needed
to normalize the entropy maximizer. The second constructs one
nonnegative multiplier per sum, with exponentially small squared error.
Both hold for arbitrary finite additive commutative monoids.
-/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy BalanceWalk Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M] {D N : ℕ} {K L : ℝ} {p μ : Law M}
  (hD : 1 ≤ D) (hN : N = ⌈exp (500*(D:ℝ))⌉₊) (hK : 1 ≤ K)
  (hlog : 10^15*(D:ℝ)^2 ≤ log K) (hL : L = 10^4*(D:ℝ)^2)
  (hs : log ((univ.filter (fun a => 0 < blend p μ a)).card:ℝ) ≤ 10^25*(D:ℝ)^4)
  (hd : MonoidRows.Decoder (blend p μ) K)

include hD hN hK hlog hL hs hd

theorem field_lower (hl : ∀ i < N, MonoidRows.loss (blend p μ) (i+1) ≤ L/8) :
    p.H - L/2 ≤ p.E (field (blend p μ) N) := by
  have he := loss_bound hD hN hK hlog hs hd
  refine le_trans ?_ (field_lower_of p μ (n_pos hN) hl he)
  have hv := exp_le_one_iff.mpr (neg_nonpos.mpr (log_nonneg hK))
  linarith only [hv,L_large hD hL]

theorem amplitudes {Z : ℝ} (hz : exp (-L/2) ≤ Z)
    (hm : ∀ a, μ a = (p a)^2 * exp (field (blend p μ) N a) / Z) :
    ∃ V : M → ℝ, (∀ h, 0 ≤ V h) ∧
      (∑ a, ∑ b, (√(μ a * μ b) - p a * p b * V (a+b))^2) ≤ exp (-190*(D:ℝ)) := by
  let θ := blend p μ
  refine ⟨multiplier θ N Z, multiplier_nn θ N ((exp_pos _).trans_le hz),?_⟩
  refine (comparison (n_pos hN) (by linarith only [L_large hD hL]) hz hm).trans ?_
  have he := entropy_cost (θ := θ) hD hN hs
  have hl := (mul_le_mul_of_nonneg_left (loss_bound hD hN hK hlog hs hd)
    (show 0 ≤ 80 * exp L by positivity)).trans (decoder_cost hD hlog hL)
  exact (add_le_add he hl).trans_eq (add_halves _)

end LogRank.Balance
