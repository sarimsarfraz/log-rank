module

public import LogRank.GroupEntropy.Walk
public import LogRank.GroupEntropy.Separate
public import LogRank.GroupEntropy.Dimensions

/-!
# Uncertainty of one factor from the product law

Take X = K^(1/8) and q = 8d. With noise duration at most X and
affinity cutoff 1/X, the restriction budget and both coding errors
are controlled uniformly in the number of factors.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

theorem half_le_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  exact h

theorem log_two_le_log_double {n : ℕ} (hn : 1 ≤ n) : log 2 ≤ log (2 * (n:ℝ)) := by
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact log_le_log (by norm_num) (by linarith)

theorem log_double_pos {n : ℕ} (hn : 1 ≤ n) : 0 < log (2 * (n:ℝ)) :=
  (log_pos (by norm_num : (1:ℝ) < 2)).trans_le (log_two_le_log_double hn)

/-- Coefficient of log(2n) in the information bound. -/
def coefficient (q : ℕ) : ℕ := 4*q^2 + 4*q + 16

theorem coefficient_pos (q : ℕ) : 0 < coefficient q := by unfold coefficient; omega

private theorem coefficient_bound {n q : ℕ} (hn : 1 ≤ n) :
    2 * (q : ℝ) * (q * log (4 * (n:ℝ))) + 2 * (q + 4 : ℝ) ≤
      coefficient q * log (2 * (n:ℝ)) := by
  have hlog := log_two_le_log_double hn
  have hl : log (4 * (n:ℝ)) ≤ 2 * log (2 * (n:ℝ)) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [show 4 * (n:ℝ) = 2 * (2 * (n:ℝ)) by ring,log_mul two_ne_zero (by positivity)]
    linarith
  have hh := half_le_log_two.trans hlog
  unfold coefficient
  push_cast
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (q:ℝ)),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) q)]

private theorem room {X H : ℝ} {t q : ℕ} (hx : 1 ≤ X)
    (hq : 16 * (q:ℝ) + 3 ≤ X) (ht : (t:ℝ) ≤ X) (hH : H ≤ t * (q * log X)) :
    16 * H / (X⁻¹)^2 + 2 + t ≤ X^8 := by
  have hx' : 0 < X := by linarith
  have h : H ≤ q * X^2 := by
    calc
      _ ≤ (t:ℝ) * (q * log X) := hH
      _ ≤ X * (q * X) := by
        have hl := log_nonneg hx
        gcongr
        exact log_le_self hx'.le
      _ = _ := by ring
  rw [inv_pow,div_inv_eq_mul]
  have h₁ : 1 ≤ X^4 := one_le_pow₀ hx
  have h₂ : X ≤ X^4 := le_self_pow₀ hx (by norm_num)
  calc
    _ ≤ (16 * (q:ℝ) + 3) * X^4 := by
      linarith [mul_le_mul_of_nonneg_right h (sq_nonneg X)]
    _ ≤ X * X^4 := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = X^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by norm_num)

private theorem small {X C : ℝ} {t : ℕ} (hx : 1 ≤ X) (hCX : 8*C ≤ X)
    (ht : (t:ℝ) ≤ X) : 8 * (t:ℝ) * (C * (X^8)⁻¹) ≤ (X⁻¹)^2 := by
  have hx' : 0 < X := by linarith
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    _ = 8*C*(t:ℝ) := by ring
    _ ≤ X * X := mul_le_mul hCX ht (by positivity) hx'.le
    _ = X^2 := by ring
    _ ≤ X^6 := pow_le_pow_right₀ hx (by norm_num)
    _ = _ := by field_simp

private theorem bad_cost {X C m L : ℝ} {q : ℕ} (hx : 1 ≤ X) (hC : 0 ≤ C)
    (hCX : q*C ≤ X) (hL : 0 ≤ L) (hL' : L ≤ q * log X)
    (hm : m ≤ C * (X^8)⁻¹) : m * L ≤ 1 := by
  have hx' : 0 < X := by linarith
  calc
    _ ≤ C * (X^8)⁻¹ * ((q:ℝ)*X) :=
      mul_le_mul hm (hL'.trans (mul_le_mul_of_nonneg_left (log_le_self hx'.le)
        (by positivity))) hL (by positivity)
    _ = ((q:ℝ) * C * X) / X^8 := by ring
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (mul_le_mul_of_nonneg_right hCX hx'.le).trans
        (by rw [← sq]; exact pow_le_pow_right₀ hx (by norm_num))

variable {A T : Type} [Fintype A] [Fusion A] (D : Degrees A) (R : Restrictions A T)
  (p : Law A)

theorem loss_bound {X C : ℝ} {q : ℕ}
    (hX : 3 + 16 * (q:ℝ) + 8*C + q*C ≤ X)
    (hC : 0 ≤ C) (hq : 1 ≤ q) {S : Finset A}
    (hs : ∀ x, 0 < p x → x ∈ S) (hsize : (∑ x ∈ S, D.dim x : ℕ) ≤ X^q)
    (hnf : R.NoFold p S (X^8) (C * (X^8)⁻¹)) (n : ℕ) (hn : 1 ≤ n) :
    loss p n ≤ coefficient q * log (2 * (n:ℝ)) := by
  have hq' := Nat.cast_nonneg (α := ℝ) q
  have hqC := mul_nonneg hq' hC
  have hx : 1 ≤ X := by linarith
  have hx' : 0 < X := by linarith
  have hδ := inv_pos.mpr hx'
  have hcard := (Nat.cast_le.mpr (D.card_le S)).trans hsize
  have hr : 0 < (S.card : ℝ) := by
    obtain ⟨x,hx⟩ := p.exists_pos
    exact_mod_cast card_pos.mpr ⟨x,hs x hx⟩
  have hlog : log (S.card:ℝ) ≤ q * log X := by
    rw [← log_pow]
    exact log_le_log hr hcard
  have hp := p.H_le_log_card S hs
  obtain ⟨t,ht,htX,hdrop⟩ := gain_drop p hx hq (hp.trans hlog) (4*n) (by omega)
  push_cast at hdrop
  have hH := D.H_pow_le p S hs hsize t
  rw [log_pow] at hH
  obtain ⟨F,hFS,hsep,hmass⟩ := hnf.separate (by positivity) hs t hδ
    (small hx (by linarith) htX) (room hx (by linarith) htX hH)
  have hbad := bad_cost hx hC (by linarith) (log_natCast_nonneg S.card) hlog hmass
  have hsmall : (S.card : ℝ) * (X⁻¹)^q ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv]
    exact div_le_one_of_le₀ hcard (by positivity)
  exact (loss_scale_bound p t q n ht hn (loss_step p t hs hFS hδ.le hsmall hq hsep hbad)).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left hdrop (by positivity : (0:ℝ) ≤ 2*q)) _).trans
      (coefficient_bound hn))

/-- Sufficient threshold. It is independent of the number of factors. -/
def threshold (d : ℕ) (C : ℝ) : ℝ :=
  (3 + 16 * ((8*d : ℕ):ℝ) + 8*C + ((8*d : ℕ):ℝ)*C)^8

theorem threshold_pos (d : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < threshold d C := by
  unfold threshold
  positivity

theorem coefficient_le {d : ℕ} (hd : 1 ≤ d) : coefficient (8*d) ≤ 400*d^2 := by
  unfold coefficient
  nlinarith

/-- Entropy of one label given the full product law of n independent draws.
The theorem works even for nonnegative C below one if the weight μ is unnormalized. -/
theorem factor_entropy {d : ℕ} (hd : 1 ≤ d)
    {C K : ℝ} (hC : 0 ≤ C) (hK : threshold d C ≤ K)
    {μ : A → ℝ} {S : Finset A}
    (hs : ∀ x, μ x ≠ 0 → x ∈ S) (hsize : (∑ x ∈ S, D.dim x : ℕ) ≤ K^d)
    (hnf : R.NoFold μ S K K⁻¹) (hdom : ∀ x, p x ≤ C * μ x)
    (n : ℕ) (hn : 1 ≤ n) :
    loss p (n-1) ≤ (400*d^2 : ℕ) * log (2 * (n:ℝ)) := by
  have hK' : 0 ≤ K := (threshold_pos d hC).le.trans hK
  let X := K ^ ((8:ℕ) : ℝ)⁻¹
  have hX : 0 ≤ X := Real.rpow_nonneg hK' _
  have he : X^8 = K := Real.rpow_inv_natCast_pow hK' (by norm_num)
  have hx : 3 + 16 * ((8*d : ℕ):ℝ) + 8*C + ((8*d : ℕ):ℝ)*C ≤ X := by
    rw [← pow_le_pow_iff_left₀ (n := 8) (by positivity) hX (by norm_num),he]
    exact hK
  refine (loss_mono p (Nat.sub_le n 1)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coefficient_le hd))
    (log_double_pos hn).le)
  refine loss_bound D R p hx hC (by omega) (S := S) ?_ ?_ ?_ n hn
  · intro x hx
    apply hs
    intro he
    have := hdom x
    rw [he,mul_zero] at this
    exact hx.not_ge this
  · rw [pow_mul,he]
    exact hsize
  · rw [he]
    exact hnf.dom hC hdom

end LogRank.GroupEntropy
