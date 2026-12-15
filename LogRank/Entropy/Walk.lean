module

public import LogRank.Entropy.Denoise

/-!
# Telescoping entropy increments

Compare the entropy increment at two scales in a geometric progression.
Then apply the forecast bound for successive independent samples while
keeping the same noise scale. The total entropy term telescopes.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] [AddCommGroup A] (p : Law A)

/-- Entropy increment at time t. -/
def gain (t : ℕ) : ℝ := (p.walk (t+1)).H - (p.walk t).H

/-- Uncertainty of one of n+1 independent draws given their sum. -/
def loss (n : ℕ) : ℝ := p.H - p.gain n

theorem gain_nonneg (t : ℕ) : 0 ≤ p.gain t := by
  rw [gain,walk_succ]
  exact sub_nonneg.mpr (p.H_conv_ge (p.walk t))

theorem gain_le (t : ℕ) : p.gain t ≤ p.H := by
  rw [gain,walk_succ]
  linarith [p.H_conv_le (p.walk t)]

theorem gain_anti : Antitone p.gain := by
  intro n m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [gain,gain,walk_succ,walk_succ,walk_add]
  exact H_conv_increment p (p.walk n) (p.walk k)

theorem loss_mono : Monotone p.loss := fun _ _ h =>
  sub_le_sub_left (p.gain_anti h) _

theorem loss_nonneg (n : ℕ) : 0 ≤ p.loss n := sub_nonneg.mpr (p.gain_le n)

/-- One scale has a small drop in its entropy increment. -/
theorem gain_drop {X : ℝ} (hX : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q)
    (hp : p.H ≤ q * log X) (b : ℕ) (hb : 1 < b) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ X ∧ p.gain t - p.gain (b*t) ≤ q * log (b : ℝ) := by
  have hbr : 1 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near hX hbr
  by_contra! hbad
  have hsum : (∑ _ ∈ range (N+1), (q : ℝ) * log (b : ℝ)) ≤
      ∑ j ∈ range (N+1), (p.gain (b^j) - p.gain (b^(j+1))) := by
    refine sum_le_sum fun j hj => ?_
    have hle : ((b^j : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_pow]
      exact (pow_le_pow_right₀ hbr.le (Nat.le_of_lt_succ (mem_range.mp hj))).trans hN
    rw [pow_succ']
    exact (hbad _ (Nat.one_le_pow _ _ (by omega)) hle).le
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub' (fun j => p.gain (b^j)),pow_zero] at hsum
  have hlog := log_lt_log (lt_of_lt_of_le zero_lt_one hX) hN'
  rw [log_pow] at hlog
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  linarith [mul_lt_mul_of_pos_left hlog hq',p.gain_nonneg (b^(N+1)),p.gain_le 1]

/-- Information in the common noisy sum for k input samples. -/
def spread (t k : ℕ) : ℝ := (p.walk (k+k*t)).H - (p.walk (k*t)).H

theorem spread_sum (t k : ℕ) : p.spread t k = ∑ i ∈ range k, p.gain (k*t+i) := by
  rw [spread,add_comm k (k*t)]
  simpa only [gain,add_zero,add_assoc] using
    (sum_range_sub (fun i => (p.walk (k*t+i)).H) k).symm

theorem spread_le_sum (t k : ℕ) {m : ℕ} (hm : k*t+k ≤ m) :
    (k : ℝ) * p.gain m ≤ p.spread t k := by
  rw [spread_sum]
  calc
    _ = ∑ _ ∈ range k, p.gain m := by simp
    _ ≤ _ := sum_le_sum fun i hi => p.gain_anti
      ((Nat.add_le_add_left (mem_range.mp hi).le (k*t)).trans hm)

theorem spread_succ (t k : ℕ) :
    p.spread t (k+1) =
    (p ⊛ p.walk k ⊛ (p.walk t ⊛ p.walk (k*t))).H - (p.walk t ⊛ p.walk (k*t)).H := by
  rw [spread,show (k+1)*t = t + k*t by ring,walk_add p (k+1),walk_succ,walk_add p t]

theorem loss_step (t : ℕ) {S F : Finset A} (hs : ∀ x, 0 < p x → x ∈ S) (hFS : F ⊆ S)
    {δ : ℝ} {q : ℕ} (hδ : 0 ≤ δ) (hsmall : S.card * δ^q ≤ 1) (hq : 1 ≤ q)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (p.walk t).affinity (y-x) ≤ δ)
    (hbad : (∑ x ∈ S \ F, p x) * log (S.card : ℝ) ≤ 1) (k : ℕ) :
    p.loss k ≤ (q : ℝ) * (p.gain t + p.spread t k - p.spread t (k+1)) + q + 4 := by
  let u := p.walk k
  let w := p.walk t
  let v := p.walk (k*t)
  have h := p.denoise u w _ (p.forecast_nn u w v) (p.forecast_total u w v)
    (fun _ _ _ => p.forecast_pos u w v) hs hFS hδ hsmall hq hsep hbad
  have hR := p.forecast_bound u w v
  have he : p.loss k = p.H + u.H - (p ⊛ u).H := by
    dsimp [loss,gain,u,walk_succ]
    ring
  rw [he,spread_succ,spread,walk_add p k,gain,walk_succ]
  exact h.trans (by gcongr)

theorem loss_sum_bound (t q N : ℕ) (h : ∀ k,
    p.loss k ≤ (q : ℝ) * (p.gain t + p.spread t k - p.spread t (k+1)) + q + 4) :
    ∑ k ∈ range N, p.loss k ≤
      (q : ℝ) * (N * p.gain t - p.spread t N) + N * (q + 4 : ℝ) := by
  have hsum := sum_le_sum (s := range N) (fun k _ => h k)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  have ht := sum_range_sub' (p.spread t) N
  have hzero : p.spread t 0 = 0 := by simp [spread]
  rw [sum_sub_distrib,hzero] at ht
  linarith [congrArg (fun x => (q : ℝ) * x) ht]

theorem loss_scale_bound (t q n : ℕ) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (h : ∀ k, p.loss k ≤ (q : ℝ) *
      (p.gain t + p.spread t k - p.spread t (k+1)) + q + 4) :
    p.loss n ≤ 2 * (q : ℝ) * (p.gain t - p.gain (4*n*t)) + 2 * (q + 4 : ℝ) := by
  have hN : (n : ℝ) * p.loss n ≤ ∑ k ∈ range (2*n), p.loss k := by
    rw [two_mul,sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg fun k _ => p.loss_nonneg k) ?_
    simpa using sum_le_sum (s := range n) (fun k _ =>
      p.loss_mono (Nat.le_add_right n k))
  have hle : 2*n*t + 2*n ≤ 4*n*t := by
    have := Nat.le_mul_of_pos_right (2*n) (show 0 < t by omega)
    rw [show 4*n*t = 2 * (2*n*t) by ring]
    omega
  have hg := p.spread_le_sum t (2*n) hle
  have hsum := hN.trans (p.loss_sum_bound t q (2*n) h)
  push_cast at hg hsum
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by exact_mod_cast hn)
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) q)]

end LogRank.Entropy.Law
