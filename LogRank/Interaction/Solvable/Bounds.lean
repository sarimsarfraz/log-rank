module
public import LogRank.Interaction.Solvable.Vector

/-!
# Explicit polynomial envelopes for the structural bounds

The scalar parameter L can be any convenient upper bound for
1 + log d, provided the logarithmic abelian order bound is at most
2L. This includes the choice R = 2d² in the vector theorem.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open GroupEntropy Real
open scoped Classical

lemma orderCost_le {B L : ℝ} {d : ℕ} (hb : 0 ≤ B)
    (hb' : B ≤ 2*L) (hd : 1 + log (d:ℝ) ≤ L) :
    orderCost B d ≤ 136 * L^4 := by
  have hl : 1 ≤ L := by linarith only [hd,log_natCast_nonneg d]
  have hc : 0 ≤ 1 + 4*log (d:ℝ) := by linarith only [log_natCast_nonneg d]
  have ht : B * (1 + 4 * log (d:ℝ)) ≤ 8 * L^2 :=
    (mul_le_mul hb' (show 1 + 4 * log (d:ℝ) ≤ 4*L by linarith only [hd]) hc
      (show 0 ≤ 2 * L by linarith only [hl])).trans_eq (by ring)
  have ht' := pow_le_pow_left₀ (mul_nonneg hb hc) ht 2
  have hp : L^2 ≤ L^4 := pow_le_pow_right₀ hl (by decide)
  unfold orderCost
  dsimp
  linarith only [ht,ht',hp]

lemma vectorCost_le {R d : ℕ} {L : ℝ}
    (hr : log (R:ℝ) ≤ 2*L) (hd : 1 + log (d:ℝ) ≤ L) :
    vectorCost R d ≤ 137 * L^4 := by
  have hl : 1 ≤ L := by linarith only [hd,log_natCast_nonneg d]
  have hp : L^1 ≤ L^4 := pow_le_pow_right₀ hl (by decide)
  unfold vectorCost
  linarith only [orderCost_le (log_natCast_nonneg _) hr hd, hp, hd]

lemma log_rank_order (r : ℕ) : log ((2*r^2 : ℕ) : ℝ) ≤ 2 * (1 + log (r:ℝ)) := by
  by_cases h : r = 0
  · simp [h]
  rw [Nat.cast_mul, Nat.cast_two, Nat.cast_pow, log_mul (by norm_num) (by positivity), log_pow,
    Nat.cast_two]
  linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma vectorCost_rank (r : ℕ) :
    vectorCost (2*r^2) r ≤ 137 * (1 + log (r:ℝ))^4 :=
  vectorCost_le (log_rank_order r) le_rfl

end LogRank.Interaction.Solvable
