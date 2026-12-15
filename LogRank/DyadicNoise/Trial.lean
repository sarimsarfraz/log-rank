module
public import LogRank.DyadicNoise.Basic
public import LogRank.Heat.Construct
public import LogRank.Heat.Dissipation

/-! A finite smoothed geometric trial law, uniform in the ambient dimension. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N T r : ℕ} {ε : ℝ}

def letters (p : Law G) := univ.filter fun a => 0 < p a

omit [AddCommGroup G] in
lemma letters_pos (p : Law G) : 0 < (letters p).card := by
  obtain ⟨x,hx⟩ := p.exists_pos
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

def flat (p : Law G) : Law G where
  mass a := if 0 < p a then 1 / ((letters p).card : ℝ) else 0
  nn _ := by split <;> positivity
  total := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (by exact_mod_cast (letters_pos p).ne' : ((letters p).card : ℝ) ≠ 0)

omit [AddCommGroup G] in
lemma flat_entropy (p : Law G) : (flat p).H ≤ log ((letters p).card : ℝ) := by
  refine (flat p).H_le_log_card _ fun a h => mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hn
  simp [flat, hn] at h

lemma trial (p : Law G) (hr : (letters p).card ≤ r) :
    ∃ w : Law G, (∀ x, 0 < w x) ∧ w.H ≤ log (r : ℝ) + 6 ∧
      ∀ a, 0 < p a → D w a ≤ log (2 * (r : ℝ)) := by
  let W := Heat.kernel (flat p)
  have hc : (0 : ℝ) < (letters p).card := by exact_mod_cast letters_pos p
  refine ⟨W.step, W.pos, W.entropy.trans (add_le_add_left ((flat_entropy p).trans
    (log_le_log hc (by exact_mod_cast hr))) _), ?_⟩
  intro a ha
  have he : flat p a = 1 / ((letters p).card : ℝ) := ite_eq_left ha
  have hx : 0 < flat p a := by rw [he]; positivity
  rw [D_eq]
  refine W.step.E_le_of_forall_le fun z _ => (W.log_shift hx z).trans ?_
  rw [he, one_div, div_inv_eq_mul]
  exact log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num))

lemma fee_upper (w : Law G) (N T : ℕ) (he : 0 ≤ ε) :
    fee w N T ε ≤ ε * (topTime N : ℝ) * w.H := by
  let q := w.walk (topTime N)
  have h : ε / (2 * T) * (q.walk T).H ≤ ε / 2 * q.H := by
    by_cases ht : T = 0
    · simp only [ht, Nat.cast_zero, mul_zero, div_zero, zero_mul]
      exact mul_nonneg (by positivity) q.H_nonneg
    calc
      _ ≤ ε / (2 * T) * (T * q.H) := mul_le_mul_of_nonneg_left (q.H_walk_le T) (by positivity)
      _ = _ := by field_simp
  have hq := mul_le_mul_of_nonneg_left (w.H_walk_le (topTime N)) he
  change ε * q.H ≤ _ at hq
  change ε / 2 * q.H + ε / (2 * T) * (q.walk T).H ≤ _
  linarith

lemma Minimum.trial_bound (h : Minimum p w N T ε) (hs : (letters p).card ≤ r) (he : 0 ≤ ε) :
    potential p w N T ε ≤ log (2 * (r : ℝ)) + ε * topTime N * (log (r : ℝ) + 6) := by
  obtain ⟨v,hv,hH,hd⟩ := trial p hs
  apply (h.le v hv).trans
  unfold potential
  refine add_le_add ?_ ((fee_upper v N T he).trans (mul_le_mul_of_nonneg_left hH (by positivity)))
  apply log_le_log (Z_pos _ _ _)
  have hr : (0 : ℝ) < r := by exact_mod_cast (letters_pos p).trans_le hs
  refine p.E_le_of_forall_le fun a ha => ?_
  exact (Real.exp_le_exp.mpr ((price_le hv N a).trans (hd a ha))).trans_eq (exp_log (by positivity))

lemma log_two_le (r : ℕ) (hr : 1 ≤ r) : 1 / 2 ≤ log (2 * (r : ℝ)) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ 2 * r))
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem Minimum.bound (h : Minimum p w N T ε) (hr : 2 ≤ r)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r) (he : 0 ≤ ε)
    (ht : ε * (topTime N : ℝ) ≤ 1) : potential p w N T ε ≤ 20 * log (2 * (r : ℝ)) := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hl : log (r : ℝ) ≤ log (2 * (r : ℝ)) := log_le_log (by linarith) (by linarith)
  have hk := mul_le_mul_of_nonneg_right ht (add_nonneg (log_nonneg h1) (by norm_num : (0:ℝ) ≤ 6))
  apply (h.trial_bound hs he).trans
  linarith [log_two_le r (by omega)]

end LogRank.Dyadic
