module
public import LogRank.Heat.Increment
public import LogRank.Entropy

/-!
# Selecting a length with small posterior dependence

Equation (11) in the stretched-exponential argument follows from the
unconditional summand entropy bound. This bypasses the regular-label
cutoff and the conversion from truncated entropy.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat.Rows
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

/-- The entropy budget at length 2N controls a single length in the
preceding interval, with no additive error in the averaging argument. -/
theorem exists_mean_gap {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : 4 * η.loss (2*N) ≤ (N:ℝ) * δ^2) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ 2*N ∧ (η.walk n).E (gap η n) ≤ δ := by
  let f (i : ℕ) := η.loss (N-1+i)
  have hf : ∑ i ∈ range N, 4 * (f (i+1) - f i) ≤ ∑ _ ∈ range N, δ^2 := by
    rw [← mul_sum,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)) h
    exact (sub_le_self _ (η.loss_nonneg _)).trans (η.loss_mono (by omega))
  obtain ⟨i,hi,hi'⟩ := exists_le_of_sum_le
    (show (range N).Nonempty from ⟨0,mem_range.mpr hN⟩) hf
  rw [mem_range] at hi
  refine ⟨N-1+i+2,by omega,by omega,?_⟩
  exact (sq_le_sq₀ ((η.walk _).E_nonneg (gap_nn η _)) hδ).mp
    ((mean_gap_sq η (N-1+i)).trans hi')


variable {D K : ℝ} {d N : ℕ}

private theorem budget_le (hd : 1 ≤ d) (hD : (d:ℝ) ≤ D) :
    (budget (8*d) : ℝ) ≤ 304 * D^2 := by
  have hd' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  unfold budget
  push_cast
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg d) hD 2]

theorem gap_threshold (hd : 1 ≤ d) (hD : (d:ℝ) ≤ D) (hl : 1024*D^2 ≤ log K)
    (hK : 0 < K) : threshold d 1 ≤ K := by
  rw [← Real.log_le_log_iff (by unfold threshold; positivity) hK,threshold,log_pow]
  push_cast
  have hu := log_le_sub_one_of_pos (by positivity : 0 < 1 + 2*1*(8*(d:ℝ))^2)
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg d) hD 2]

private theorem gap_log (hD : 1 ≤ D) (hN : 1 ≤ N) (hn : (N:ℝ) ≤ 2 * exp (100 * D^2)) :
    log (2 * ((2*N:ℕ):ℝ)) ≤ 107 * D^2 := by
  have ih : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  push_cast
  refine (log_le_log (by positivity) (show 2 * (2 * (N:ℝ)) ≤ 8 * exp (100 * D^2) by
    linarith)).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

private theorem gap_power (hD : 1 ≤ D) :
    4 * (304 * D^2 * (107 * D^2)) ≤ exp (20 * D^2) := by
  have hd := zero_lt_one.trans_le hD
  calc
    _ = 130112 * D^4 := by ring
    _ ≤ 2^17 * D^4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := by
      rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow]
      push_cast
      nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
        log_le_sub_one_of_pos hd]

theorem gap_price (hd : 1 ≤ d) (hD : (d:ℝ) ≤ D) (hN : 1 ≤ N)
    (hn : exp (100 * D^2) ≤ N) (hn' : (N:ℝ) ≤ 2 * exp (100 * D^2)) :
    4 * (budget (8*d) * log (2 * ((2*N:ℕ):ℝ))) ≤ (N:ℝ) * exp (-40 * D^2)^2 := by
  have hD' := (Nat.one_le_cast.mpr hd).trans hD
  have hlog := gap_log hD' hN hn'
  calc
    _ ≤ 4 * (304 * D^2 * (107 * D^2)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (budget_le hd hD) hlog ?_ (by positivity))
        (by norm_num)
      exact log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num)
        (Nat.one_le_cast.mpr (by omega)))
    _ ≤ exp (20 * D^2) := gap_power hD'
    _ = exp (100 * D^2) * exp (-40 * D^2)^2 := by
      rw [sq (exp _),← exp_add,← exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg _)

theorem gap_loss {S : Finset G} (hd : 1 ≤ d)
    (hK : threshold d 1 ≤ K) (hs : ∀ x, 0 < η x → x ∈ S)
    (hc : (S.card:ℝ) ≤ K^d) (hnf : NoFold η S K) (n : ℕ) (hn : 1 ≤ n) :
    η.loss n ≤ budget (8*d) * log (2 * (n:ℝ)) := by
  have hK' : 0 ≤ K := le_trans (by unfold threshold; positivity) hK
  let X := K ^ ((8:ℕ) : ℝ)⁻¹
  have hx : 0 ≤ X := rpow_nonneg hK' _
  have he : X^8 = K := rpow_inv_natCast_pow hK' (by norm_num)
  have ht : 1 + 2*1*((8*d : ℕ) : ℝ)^2 ≤ X := by
    rw [← pow_le_pow_iff_left₀ (n := 8) (by positivity) hx (by norm_num),he]
    exact hK
  refine η.loss_bound ht zero_le_one (by omega) (μ := η) hs ?_ (by simp) ?_ n hn
  · rw [pow_mul,he]
    exact hc
  · rw [he]
    exact hnf

/-- Select a length as in the conditional experiment of the abelian
inverse theorem. The length and precision use the exact draft constants. -/
theorem gap_bound {S : Finset G} (hd : 1 ≤ d) (hD : (d:ℝ) ≤ D)
    (hK : threshold d 1 ≤ K) (hs : ∀ x, 0 < η x → x ∈ S)
    (hc : (S.card:ℝ) ≤ K^d) (hnf : NoFold η S K) :
    ∃ n : ℕ, ⌈exp (100 * D^2)⌉₊ ≤ n ∧ n ≤ 2 * ⌈exp (100 * D^2)⌉₊ ∧
      (η.walk n).E (gap η n) ≤ exp (-40 * D^2) := by
  let N := ⌈exp (100 * D^2)⌉₊
  have hn : exp (100 * D^2) ≤ N := Nat.le_ceil _
  have he : 1 ≤ exp (100 * D^2) := one_le_exp (by positivity)
  have hN : 1 ≤ N := Nat.one_le_cast.mp (he.trans hn)
  have hn' : (N:ℝ) ≤ 2 * exp (100 * D^2) := by
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
  refine exists_mean_gap η hN (exp_pos _).le ?_
  exact (mul_le_mul_of_nonneg_left (gap_loss η hd hK hs hc hnf (2*N) (by omega))
    (by norm_num)).trans (gap_price hd hD hN hn hn')

end LogRank.Heat.Rows

