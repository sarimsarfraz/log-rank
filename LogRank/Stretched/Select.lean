module
public import LogRank.Stretched.Scale
public import LogRank.Heat.Gap

/-! Choosing the sample length and the weak-input information scale. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem entropy_threshold (hd : 1 ≤ d) (hD : d ≤ D)
    (hk : 1 ≤ K) (hK : 10^15*(D:ℝ)^3 ≤ log K) : Entropy.threshold d 1 ≤ K := by
  have hp := zero_lt_one.trans_le hk
  unfold Entropy.threshold
  rw [← log_le_log_iff (by positivity) hp,log_pow]
  push_cast
  have he := log_le_sub_one_of_pos (show (0:ℝ) < 1 + 2*1*(8*(d:ℝ))^2 by positivity)
  have hD' : (d:ℝ) ≤ D := Nat.cast_le.mpr hD
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hD' 2
  have ht := pow_le_pow_right₀ (Nat.one_le_cast.mpr (hd.trans hD) : (1:ℝ) ≤ D)
    (show 2 ≤ 3 by decide)
  linarith only [he,hh,ht,hK,sq_nonneg (d:ℝ)]

theorem select_scale {S : Finset G} (hd : 1 ≤ d) (hD : D = 10^9*d)
    (hk : 1 ≤ K) (hK : 10^15 * (D:ℝ)^3 ≤ log K)
    (hs : ∀ a, 0 < η a → a ∈ S)
    (hc : (S.card:ℝ) ≤ K^d) (hnf : NoFold η S K) :
    ∃ n : ℕ, Scale d D n K (10^4 * (D:ℝ)^3) ∧
      (η.walk n).E (Rows.gap η n) ≤ exp (-40*(D:ℝ)^2) := by
  have h₁ : d ≤ D := by rw [hD]; exact Nat.le_mul_of_pos_left _ (by norm_num)
  have h₂ : (1:ℝ) ≤ D := Nat.one_le_cast.mpr (hd.trans h₁)
  obtain ⟨n,hn,hn',hg⟩ := Rows.gap_bound η hd (Nat.cast_le.mpr h₁)
    (entropy_threshold hd h₁ hk hK) hs hc hnf
  refine ⟨n,⟨hd,hD,rfl,hK,hk,(Nat.le_ceil _).trans (Nat.cast_le.mpr hn),?_⟩,hg⟩
  have ha : 1 ≤ exp (100*(D:ℝ)^2) := one_le_exp (by positivity)
  have hb : (n:ℝ) ≤ 2 * exp (100*(D:ℝ)^2) + 2 := by
    have ht := Nat.cast_le (α := ℝ) |>.mpr hn'
    push_cast at ht
    linarith only [ht, Nat.ceil_lt_add_one (exp_pos (100*(D:ℝ)^2)).le]
  apply le_trans (b := 4 * exp (100*(D:ℝ)^2)) (by linarith only [ha,hb])
  exact absorb_exp (by nlinarith only [h₂])

theorem Scale.entropy_size {n : ℕ} (h : Scale d D n K L) : (d:ℝ) + 1 ≤ log K := by
  linarith only [h.hK,h.D3,h.D2,h.dD,h.d1]

end LogRank.Stretched
