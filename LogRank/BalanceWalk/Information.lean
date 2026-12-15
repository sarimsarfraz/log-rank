module
public import LogRank.BalanceWalk.Decoder

/-!
# The mean of the centered gradient

The expectation of the insertion divergence is the entropy of one
letter minus its conditional entropy given the sum. The centered
gradient is the divergence minus the entropy erased by translation.
The first statement uses the exact posterior on an arbitrary monoid.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceWalk
open Entropy Entropy.Law Balance Finset Real
open scoped Classical

variable {M : Type} [Fintype M] (p μ : Law M)

lemma blend_left (a : M) : p a ≤ 2 * blend p μ a := by
  rw [blend_apply]
  linarith only [μ.nn a]

lemma blend_right (a : M) : μ a ≤ 2 * blend p μ a := by
  rw [blend_apply]
  linarith only [p.nn a]

lemma blend_ac : p.AC (blend p μ) :=
  fun a ha => pos_of_mul_pos_right (ha.trans_le (blend_left p μ a)) (by norm_num)

lemma blend_E (f : M → ℝ) (hf : ∀ x, 0 < blend p μ x → 0 ≤ f x) :
    p.E f ≤ 2 * (blend p μ).E f := by
  rw [E,E,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  rcases ((blend p μ).nn x).eq_or_lt with he|he
  · have hp := blend_left p μ x
    rw [← he,mul_zero] at hp ⊢
    rw [le_antisymm hp (p.nn x)]
  exact mul_le_mul_of_nonneg_right (blend_left p μ x) (hf x he)

variable [AddCommMonoid M] (θ : Law M)

lemma posterior_formula (t : ℕ) (z a : M) :
    MonoidRows.p θ (t+1) z a = θ a * inserted θ t a z / MonoidHeat.walk θ (t+1) z := by
  rw [MonoidRows.p,inserted,push_eq_prob,Nat.add_sub_cancel]

lemma information (t : ℕ) :
    θ.E (fun a => -log (θ a) - singleD θ t a) = MonoidRows.loss θ (t+1) := by
  rw [MonoidRows.loss,MonoidRows.E_p_total θ t (fun z a => -log (MonoidRows.p θ (t+1) z a))]
  refine θ.E_congr fun a ha => ?_
  let q := inserted θ t a
  change -log (θ a) - q.E _ = _
  rw [← q.E_const (-log (θ a)), ← E_sub]
  refine Eq.trans (b := q.E (fun z => -log (MonoidRows.p θ (t+1) z a))) ?_ (E_push _ _ _)
  refine q.E_congr fun z hz => ?_
  have hw := insert_ac θ t ha z hz
  rw [posterior_formula,log_div (mul_pos ha hz).ne' hw.ne',log_mul ha.ne' hz.ne']
  unfold q
  ring

lemma E_singleD_lower (t : ℕ) :
    p.H - 2 * MonoidRows.loss (blend p μ) (t+1) ≤ p.E (singleD (blend p μ) t) := by
  let θ := blend p μ
  have h := blend_E p μ (fun a => -log (θ a) - singleD θ t a)
    (fun _ ha => sub_nonneg.mpr (singleD_le θ t ha))
  rw [information θ, E_sub, E_neg] at h
  have he := KL_nonneg (blend_ac p μ)
  rw [KL,E_sub,E_log] at he
  unfold θ at h
  linarith only [h,he]

lemma field_lower_of {N : ℕ} (hn : 0 < N) {L ε : ℝ}
    (hl : ∀ i < N, MonoidRows.loss (blend p μ) (i+1) ≤ L)
    (he : (blend p μ).E (loss (blend p μ) N) ≤ ε) :
    p.H - 2 * L - 2 * ε ≤ p.E (field (blend p μ) N) := by
  let θ := blend p μ
  have hd := (blend_E p μ (loss θ N) (fun a _ => loss_nn θ N a)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  have hh : p.H - 2 * L ≤ p.E (potential θ N) := by
    unfold potential
    rw [E_avg p N (singleD θ), ← avg_const hn (p.H - 2 * L)]
    refine avg_mono fun i hi => ?_
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hl i hi) (by norm_num)) _).trans
      (E_singleD_lower p μ i)
  rw [show field θ N = (fun a => potential θ N a - loss θ N a) from funext (field_center θ N),
    E_sub]
  exact sub_le_sub hh hd

end LogRank.BalanceWalk
