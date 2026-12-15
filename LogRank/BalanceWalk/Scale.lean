module
public import LogRank.BalanceWalk.Comparison

/-! # Quantitative bounds for the ordinary walks and the decoder error -/
@[expose] public section
noncomputable section
namespace LogRank.BalanceWalk
open Entropy Balance Finset Real
open scoped Classical

lemma absorb {a b c : ℝ} (h : a + c ≤ b + 1) :
    c * exp a ≤ exp b := by
  refine (mul_le_mul_of_nonneg_right (le_trans (by linarith : c ≤ b-a+1)
    (add_one_le_exp _)) (exp_pos a).le).trans_eq ?_
  rw [← exp_add,sub_add_cancel]

lemma decoder_numeric {K A : ℝ} (hk : 1 ≤ K) (hlog : 10 ≤ log K)
    (ha : A ≤ K) {t : ℕ} (ht : (t:ℝ) ≤ K^2) :
    exp (-2*log K) + ((t:ℝ) * A - log (exp (-2*log K))) * K ^ (-(8:ℝ)) ≤
      exp (-log K) := by
  have hk' := zero_lt_one.trans_le hk
  have h₁ : (t:ℝ) * A ≤ K^2 * K :=
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right ht hk'.le)
  have h₂ : K ≤ K^3 := by simpa using pow_le_pow_right₀ hk (by decide : 1 ≤ 3)
  have h₃ : (t:ℝ) * A - -2 * log K ≤ 3 * K^3 := by
    linarith only [h₁,h₂,log_le_sub_one_of_pos hk']
  rw [log_exp, rpow_def_of_pos hk']
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)) ?_
  have he : 3 * K^3 * exp (log K * -8) ≤ 3 * exp (-2*log K) := by
    have hp : K^3 = exp (3*log K) := by
      simpa [exp_log hk'] using (exp_nat_mul (log K) 3).symm
    rw [hp,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hlog])) (by norm_num)
  linarith only [he,absorb (a := -2*log K) (b := -log K) (c := 4) (by linarith only [hlog])]

variable {D N : ℕ} {K L : ℝ}

lemma poly_le_exp (hD : 1 ≤ D) : 10^25 * (D:ℝ)^4 ≤ exp (125*(D:ℝ)) := by
  have hd : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr hD
  have h₂ := log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 2^4)
  rw [log_pow] at h₂
  have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow]
  push_cast at h₂ ⊢
  linarith only [hd,h₁,h₂,log_le_sub_one_of_pos (zero_lt_one.trans_le hd)]

lemma n_pos (hN : N = ⌈exp (500*(D:ℝ))⌉₊) : 0 < N :=
  hN.symm ▸ Nat.ceil_pos.mpr (exp_pos _)

lemma large_K (hD : 1 ≤ D) (hlog : 10^15*(D:ℝ)^2 ≤ log K) :
    500*(D:ℝ) ≤ log K ∧ 10 ≤ log K := by
  have hd : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr hD
  have hh : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith only [hd]
  constructor <;> linarith only [hd,hh,hlog]

lemma L_large (hD : 1 ≤ D) (hL : L = 10^4*(D:ℝ)^2) : 10000 ≤ L := by
  linarith only [hL,one_le_pow₀ (Nat.one_le_cast.mpr hD : 1 ≤ (D:ℝ)) (n := 2)]

variable {M : Type} [Fintype M] {θ : Law M}

lemma entropy_cost (hD : 1 ≤ D) (hN : N = ⌈exp (500*(D:ℝ))⌉₊)
    (hs : log ((support θ).card:ℝ) ≤ 10^25 * (D:ℝ)^4) :
    64 * θ.H / N ≤ exp (-190*(D:ℝ))/2 := by
  have hd : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr hD
  have hn : exp (500*(D:ℝ)) ≤ (N:ℝ) := hN.symm ▸ Nat.le_ceil _
  have he := (log_support θ).trans (hs.trans (poly_le_exp hD))
  rw [div_le_div_iff₀ ((exp_pos _).trans_le hn) (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
  rw [← exp_add]
  linarith only [he,absorb (a := 125*(D:ℝ)) (b := -190*D + 500*D) (c := 128)
    (by linarith only [hd])]

lemma decoder_cost (hD : 1 ≤ D) (hlog : 10^15*(D:ℝ)^2 ≤ log K)
    (hL : L = 10^4*(D:ℝ)^2) :
    80 * exp L * exp (-log K) ≤ exp (-190*(D:ℝ))/2 := by
  have hd : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr hD
  have hh : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith only [hd]
  rw [mul_assoc,← exp_add]
  linarith only [absorb (a := L + -log K) (b := -190*(D:ℝ)) (c := 160)
    (by linarith only [hd,hh,hlog,hL])]

variable [AddCommMonoid M]

lemma loss_bound (hD : 1 ≤ D) (hN : N = ⌈exp (500*(D:ℝ))⌉₊) (hK : 1 ≤ K)
    (hlog : 10^15*(D:ℝ)^2 ≤ log K)
    (hs : log ((support θ).card:ℝ) ≤ 10^25 * (D:ℝ)^4) (hd : MonoidRows.Decoder θ K) :
    θ.E (loss θ N) ≤ exp (-log K) := by
  obtain ⟨he,hg⟩ := large_K hD hlog
  have hk' := zero_lt_one.trans_le hK
  have hp : exp (500*(D:ℝ)) ≤ K := (exp_le_exp.mpr he).trans_eq (exp_log hk')
  have hu := hs.trans ((poly_le_exp hD).trans ((exp_le_exp.mpr
    (by linarith only [Nat.cast_nonneg (α := ℝ) D] : 125*(D:ℝ) ≤ 500*D)).trans hp))
  unfold loss
  rw [E_avg θ N (erased θ)]
  refine avg_le (n_pos hN) fun i hi => ?_
  rw [hN] at hi
  have hi' : (i:ℝ) ≤ K^2 :=
    (Nat.lt_ceil.mp hi).le.trans (hp.trans (by simpa using pow_le_pow_right₀ hK (by decide : 1 ≤ 2)))
  exact (decoder_bound θ hd (exp_pos _) (exp_le_one_iff.mpr (by linarith only [hg])) i hi').trans
    (decoder_numeric hK hg hu hi')

end LogRank.BalanceWalk
