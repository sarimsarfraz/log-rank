module
public import LogRank.DyadicNoise.Charge

/-!
# Divergence control on letters and their pairwise sums
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N T r : ℕ} {ε : ℝ}

lemma Minimum.D_letter (h : Minimum p w N T ε) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (he : 0 ≤ ε) (hsmall : (N : ℝ) * ε * topTime N ≤ 1) {a : G} (ha : 0 < p a) :
    D w a ≤ 2 * (2 * log 2 - log (tilt p w N a)) := by
  let μ := tilt p w N
  have hx : 0 < μ a := tilt_pos_iff.mpr ha
  have hu : μ a * exp (D w a) ≤ 2 * 2 * exp (D w a / 2) := by
    calc
      _ ≤ μ a * (2 * (decay w a a + 1)) :=
        mul_le_mul_of_nonneg_left (exp_le_decay_self h.pos a) hx.le
      _ = 2 * (μ a * decay w a a + μ a) := by ring
      _ ≤ 2 * (D w a + 1) := mul_le_mul_of_nonneg_left
        (add_le_add (h.letter_charge hn ht he hsmall a a) (μ.le_one _)) (by norm_num)
      _ ≤ _ := by linarith [add_one_le_exp (D w a / 2)]
  have hl := log_le_log (mul_pos hx (exp_pos _)) hu
  rw [log_mul hx.ne' (exp_pos _).ne', log_mul (by norm_num : (2:ℝ)*2 ≠ 0) (exp_pos _).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num), log_exp, log_exp] at hl
  change D w a ≤ 2 * (2 * log 2 - log (μ a))
  linarith

lemma Minimum.D_pair (h : Minimum p w N T ε) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (he : 0 ≤ ε) (hsmall : (N : ℝ) * ε * topTime N ≤ 1) {a : G} (ha : 0 < p a)
    (b : G) : D w (a+b) ≤ D w a + 2 * D w b + log 2 - log (tilt p w N a) := by
  let μ := tilt p w N
  have hx : 0 < μ a := tilt_pos_iff.mpr ha
  let x := D w (a+b) - D w a - D w b
  have hu : μ a * exp x ≤ 2 * exp (D w b) := by
    calc
      _ ≤ μ a * (2 * (phi x + 1)) := mul_le_mul_of_nonneg_left (exp_le_phi x) hx.le
      _ ≤ μ a * (2 * (decay w a b + 1)) := by
        gcongr
        exact phi_le_decay h.pos _ _
      _ = 2 * (μ a * decay w a b + μ a) := by ring
      _ ≤ 2 * (D w b + 1) := mul_le_mul_of_nonneg_left
        (add_le_add (h.letter_charge hn ht he hsmall a b) (μ.le_one _)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)
  have hl := log_le_log (mul_pos hx (exp_pos _)) hu
  rw [log_mul hx.ne' (exp_pos _).ne', log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos _).ne',
    log_exp, log_exp] at hl
  dsimp only [x, μ] at hl
  linarith

lemma tilt_floor (hw : ∀ x, 0 < w x) {a : G} (ha : 0 < p a)
    (hp : 1 / (2 * (r:ℝ))^2 ≤ p a) (hr : 2 ≤ r)
    (hz : log (Z p w N) ≤ 20 * log (2 * (r:ℝ))) :
    -log (tilt p w N a) ≤ 22 * log (2 * (r:ℝ)) := by
  have hu := log_le_log (by positivity) hp
  rw [one_div, log_inv, log_pow, Nat.cast_ofNat] at hu
  rw [tilt_apply, log_div (mul_pos ha (exp_pos _)).ne' (Z_pos _ _ _).ne',
    log_mul ha.ne' (exp_pos _).ne', log_exp]
  linarith [price_nonneg hw N a]

lemma Minimum.logZ_le (h : Minimum p w N T ε) (hr : 2 ≤ r)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r) (he : 0 ≤ ε)
    (ht : ε * (topTime N : ℝ) ≤ 1) :
    log (Z p w N) ≤ 20 * log (2 * (r:ℝ)) :=
  (le_add_of_nonneg_right (fee_nonneg w N T he)).trans (h.bound hr hs he ht)

theorem Minimum.bounds (h : Minimum p w N T ε) (hr : 2 ≤ r)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r)
    (hp : ∀ a, 0 < p a → 1 / (2 * (r:ℝ))^2 ≤ p a)
    (hn : 1 ≤ N) (ht : 1 ≤ T) (he : 0 ≤ ε) (hsmall : (N : ℝ) * ε * topTime N ≤ 1) :
    (∀ a, 0 < p a → D w a ≤ 48 * log (2 * (r:ℝ))) ∧
    (∀ a b, 0 < p a → 0 < p b → D w (a+b) ≤ 168 * log (2 * (r:ℝ))) := by
  have hf : ε * (topTime N : ℝ) ≤ 1 := by
    rw [mul_assoc] at hsmall
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn : (1:ℝ) ≤ N)).trans hsmall
  have hz := h.logZ_le hr hs he hf
  have hl (a : G) (ha : 0 < p a) := tilt_floor h.pos ha (hp a ha) hr hz
  have h₂ : log 2 ≤ log (2 * (r:ℝ)) :=
    log_le_log (by norm_num) (le_mul_of_one_le_right (by norm_num)
      (by exact_mod_cast (by omega : 1 ≤ r)))
  have h₁ (a : G) (ha : 0 < p a) : D w a ≤ 48 * log (2 * (r:ℝ)) := by
    linarith [h.D_letter hn ht he hsmall ha, hl a ha]
  refine ⟨h₁, fun a b ha hb => ?_⟩
  linarith [h.D_pair hn ht he hsmall ha b, hl a ha, h₁ a ha, h₁ b hb, log_two_le r (by omega)]

end LogRank.Dyadic
