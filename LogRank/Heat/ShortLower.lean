module

public import LogRank.Heat.Lower

/-!
# Recovery with a separate noise law

The noise walk and the target labels need not have the same reference
measure. The entropy bound uses the support T of the noise step law.
The covering generators always come from S-S, where S contains the
support of the target law. Thus the no-fold assumption applies to S,
including when the step law has been symmetrized.
-/
@[expose] public section
noncomputable section
namespace LogRank.Heat.Kernel
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G Ω B : Type} [Fintype G] [AddCommGroup G] [Fintype Ω]
    {θ : Law G} (W : Kernel θ) {η : Law G}

/-- Apply the separated-translate inequality after discarding the
small mass of labels whose cosets were already represented. -/
theorem short_recovery (μ : Law Ω) (F : Ω → B) (A : Ω → G)
    {S T : Finset G} {K d : ℝ} {t : ℕ}
    (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : d ≤ log K)
    (ht : (t : ℝ) ≤ K ^ (2/5:ℝ)) (hs : ∀ x, 0 < η x → x ∈ S)
    (hs' : ∀ x, 0 < θ x → x ∈ T) (hcard : (T.card:ℝ) ≤ K^d)
    (hnf : NoFold η S K) (hdom : ∀ a, μ.push A a ≤ K ^ (1/100:ℝ) * η a) :
    truncH μ F A (log K / 10) ≤ info μ F (fun x => (W.p t).shift (A x)) + 4 := by
  obtain ⟨D,hD,hd',hh⟩ := (W.p t).cover_affinity S (exp_pos (-(log K / 10))).le
  have hp := zero_lt_one.trans_le hK
  have hc : 2 * (D.card:ℝ) ≤ K ^ (4/5:ℝ) := by
    have he : exp (-(log K / 10)) = K ^ (-1/10 : ℝ) := by
      rw [rpow_def_of_pos hp]; congr 1; ring
    rw [he] at hd'
    apply le_of_mul_le_mul_right _ (show 0 < (K ^ (-1/10 : ℝ)) ^ 2 by positivity)
    calc
      _ ≤ 4 * (W.p t).H := by linarith only [hd']
      _ ≤ K ^ (3/5:ℝ) := W.walk_entropy_bound hK hl hd ht hs' hcard
      _ = _ := by rw [← rpow_mul_natCast hp.le, ← rpow_add hp]; norm_num
  obtain ⟨U,hU,hinj,hleak⟩ := hnf D hD
  have hsep : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      (W.p t).affinity (b-a) ≤ exp (-(log K / 10)) := by
    intro a ha b hb hne
    exact le_of_not_gt fun h => hne
      (hinj b hb a ha (hh b (hU hb) a (hU ha) h.le)).symm
  have hsup (a) (ha : 0 < μ.push A a) : a ∈ S := by
    apply hs
    by_contra! hn
    exact ha.not_ge ((hdom a).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))
  have hcost : (μ.push A).prob (· ∉ U) * (log K / 10) ≤ 1 := by
    rw [prob_off_set _ hsup U]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) (small_leak hK hl hc)
    refine (sum_le_sum (fun a _ => hdom a)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hleak.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))) (by positivity)
  exact (trunc_info_separated μ F A hsep).trans (by linarith only [hcost])

end LogRank.Heat.Kernel
