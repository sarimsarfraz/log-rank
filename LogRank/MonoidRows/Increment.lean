module
public import LogRank.MonoidRows.Pair

/-!
# An entropy increment without subtraction

Condition on the first summand and reveal the sum of all the others.
That observation determines the total, even on a noncancellative
monoid. Comparing prediction of the second summand before and after
this extra observation proves the required one-sided inequality.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommMonoid G] (η : Law G)

def loss (n : ℕ) : ℝ :=
  (MonoidHeat.walk η n).E fun q => ∑ a, p η n q a * (-log (p η n q a))

theorem loss_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ loss η n :=
  Law.E_nonneg _ fun q => sum_nonneg fun a _ => mul_nonneg (p_nn η n q a)
    (neg_nonneg.mpr (log_nonpos (p_nn η n q a) (p_le_one η hn q a)))

theorem condH_total {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    condH (η.samples I) (fun x => ∑ j, x j) (fun x => x i) = loss η (Fintype.card I) := by
  rw [condH_eq,loss,← MonoidHeat.E_samples_sum (I := I)]
  refine (η.samples I).E_congr fun x hx => ?_
  simp only [H,E,← sum_neg_distrib,p_given_sum η i hx,mul_neg]

theorem pairInfo_split {n : ℕ} (hn : 2 ≤ n) (q : G) :
    pairInfo η n q =
      (∑ a, ∑ c, b η n q a c * (log (b η n q a c) - log (p η n q a))) +
      ∑ c, p η n q c * (-log (p η n q c)) := by
  have hc : ∀ c, (∑ a, b η n q a c) = p η n q c := by
    intro c
    simp_rw [fun a => b_comm η n q a c]
    exact b_marginal η hn q c
  have hh : (∑ c, p η n q c * (-log (p η n q c))) =
      ∑ a, ∑ c, b η n q a c * (-log (p η n q c)) := by
    rw [sum_comm (s := (univ : Finset G)) (t := univ)]
    simp only [← sum_mul,hc]
  rw [hh,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rcases (b_nn η n q a c).eq_or_lt with h|h
  · simp [← h]
  rw [log_mul (h.trans_le (b_le_p η hn q a c)).ne'
      (h.trans_le ((b_comm η n q a c).le.trans (b_le_p η hn q c a))).ne']
  ring

private theorem conditional_compare {x b p : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hp : 0 < p) (hs : 0 < x → 0 < b) :
    x * (log b - log p) ≤ x * log x + b / p - x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simpa using div_nonneg hb hp.le
  have hu := hellinger_le hx (div_nonneg hb hp.le) (fun h => div_pos (hs h) hp)
  rw [log_div (hs h).ne' hp.ne'] at hu
  linarith only [hu,sq_nonneg (√x - √(b/p))]

theorem compare_prediction {m : ℕ} {a v : G} (ha : 0 < η a)
    (hv : 0 < MonoidHeat.walk η (m+1) v) :
    (∑ c, p η (m+1) v c *
      (log (b η (m+2) (a+v) a c) - log (p η (m+2) (a+v) a))) ≤
    -(∑ c, p η (m+1) v c * (-log (p η (m+1) v c))) := by
  have hp := p_pos η ha hv
  refine (sum_le_sum fun c _ => conditional_compare (p_nn η (m+1) v c)
    (b_nn η (m+2) (a+v) a c) hp (b_pos η ha hv)).trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,b_marginal η (by omega),
    div_self hp.ne',p_total η (by omega) hv,add_sub_cancel_right]
  simp only [mul_neg,sum_neg_distrib,neg_neg]

theorem E_pairInfo (m : ℕ) :
    (MonoidHeat.walk η (m+2)).E (pairInfo η (m+2)) ≤ loss η (m+2) - loss η (m+1) := by
  rw [funext (pairInfo_split η (show 2 ≤ m+2 by omega))]
  rw [E_add,E_b_remove η m (fun q a c => log (b η (m+2) q a c) - log (p η (m+2) q a))]
  rw [sub_eq_add_neg,add_comm]
  apply add_le_add le_rfl
  refine η.E_le_of_forall_le fun _ ha => ?_
  rw [loss,← E_neg]
  exact Law.E_mono _ fun _ hv => compare_prediction η ha hv

theorem mean_gap_sq (m : ℕ) :
    ((MonoidHeat.walk η (m+2)).E (gap η (m+2)))^2 ≤ 4 * (loss η (m+2) - loss η (m+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (E_pairInfo η m) (by norm_num))
  rw [← E_mul_left]
  exact ((MonoidHeat.walk η _).sq_E_le _).trans
    ((MonoidHeat.walk η _).E_mono fun _ h => gap_sq η (by omega) h)

theorem exists_mean_gap {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : 4 * loss η (2*N) ≤ (N:ℝ) * δ^2) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ 2*N ∧ (MonoidHeat.walk η n).E (gap η n) ≤ δ := by
  let f (i : ℕ) := loss η (N+i)
  have hf : ∑ i ∈ range N, 4 * (f (i+1) - f i) ≤ ∑ _ ∈ range N, δ^2 := by
    rw [← mul_sum,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)) h
    rw [show f N = loss η (2*N) from congrArg (loss η) (show N+N = 2*N by omega)]
    exact sub_le_self _ (loss_nonneg η (by omega))
  obtain ⟨i,hi,hi'⟩ := exists_le_of_sum_le
    (show (range N).Nonempty from ⟨0,mem_range.mpr hN⟩) hf
  rw [mem_range] at hi
  refine ⟨N+i+1,by omega,by omega,?_⟩
  apply (sq_le_sq₀ ((MonoidHeat.walk η _).E_nonneg (gap_nn η _)) hδ).mp
  have h' := mean_gap_sq η (N+i-1)
  rw [show N+i-1+2 = N+i+1 by omega,show N+i-1+1 = N+i by omega] at h'
  exact h'.trans hi'

end LogRank.MonoidRows
