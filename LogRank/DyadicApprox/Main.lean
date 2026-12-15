module
public import LogRank.DyadicApprox.Comparison

/-!
# Quantitative Walsh obstructions to a small signed square

No sign assumption on the price coefficients is needed. Three versions charge
the clipped loss, the positive coefficients weighted by participation, or their total.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {f : G → Bool} {w : Law (freq f)} {N T r : ℕ} {B L : ℝ}

theorem signed_price_loss (hG : ∀ x : G, x + x = 0) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    1 - (1 / Z (spectrum f) w N)^2 ≤
      4 * B * √(defect (spectrum f) w N) + 2 * B * √(priceLoss (price w N) (tilt (spectrum f) w N)) := by
  have hh := approximate_cross (freq_binary hG f) hB hf (signed_sq w N hG)
  simp_rw [signed_square w N hG] at hh
  simpa [ite_pow] using hh

theorem signed_active (hG : ∀ x : G, x + x = 0) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    1 - (1 / Z (spectrum f) w N)^2 ≤
      4 * B * √(defect (spectrum f) w N) + 4 * B * √(activeMass (price w N) (tilt (spectrum f) w N)) := by
  refine (signed_price_loss hG hB hf).trans (add_le_add_right ?_ _)
  have hh := Real.sqrt_le_sqrt (priceLoss_le_active (price w N) (tilt (spectrum f) w N))
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show √(4:ℝ) = 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*B)).trans_eq ?_
  ring

theorem signed_approx (hG : ∀ x : G, x + x = 0) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    1 - (1 / Z (spectrum f) w N)^2 ≤
      4 * B * √(defect (spectrum f) w N) + 8 * B * priceMass (price w N) := by
  refine (signed_price_loss hG hB hf).trans (add_le_add_right ?_ _)
  refine (mul_le_mul_of_nonneg_left (priceLoss_le_mass _ _) (by positivity : 0 ≤ 2*B)).trans_eq ?_
  ring

lemma scaled_defect (B : ℝ) (hB : 0 < B) {δ : ℝ} (hd : δ ≤ 48 / L^8) :
    4 * B * √δ ≤ 28 * B / L^4 := by
  have hh : √δ ≤ 7 / L^4 := by
    refine sqrt_le_iff.mpr ⟨by positivity, hd.trans ?_⟩
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*B)).trans_eq ?_
  ring

theorem signed_price_loss_scale
    (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    1 - (1 / Z (spectrum f) w N)^2 ≤ 28 * B / L^4 + 2 * B * √(priceLoss (price w N) (tilt (spectrum f) w N)) :=
  (signed_price_loss hG hB hf).trans (add_le_add_left
    (scaled_defect B hB (signed_defect hG h hr hs hL hl htop hn ht)) _)

theorem signed_active_scale
    (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    1 - (1 / Z (spectrum f) w N)^2 ≤ 28 * B / L^4 + 4 * B * √(activeMass (price w N) (tilt (spectrum f) w N)) :=
  (signed_active hG hB hf).trans (add_le_add_left
    (scaled_defect B hB (signed_defect hG h hr hs hL hl htop hn ht)) _)

theorem signed_approx_scale
    (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    1 - (1 / Z (spectrum f) w N)^2 ≤ 28 * B / L^4 + 8 * B * priceMass (price w N) :=
  (signed_approx hG hB hf).trans (add_le_add_left
    (scaled_defect B hB (signed_defect hG h hr hs hL hl htop hn ht)) _)

end LogRank.Dyadic

#print axioms LogRank.Dyadic.approximate_cross
#print axioms LogRank.Dyadic.signed_price_loss
#print axioms LogRank.Dyadic.signed_price_loss_scale
#print axioms LogRank.Dyadic.signed_active
#print axioms LogRank.Dyadic.signed_active_scale
#print axioms LogRank.Dyadic.signed_approx
#print axioms LogRank.Dyadic.signed_approx_scale
