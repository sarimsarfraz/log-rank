module
public import LogRank.Balance.Box
public import LogRank.BalanceWalk.Basic

/-!
# The box constraints are inactive in the exchange inequality

The highest score beats the score at any upper boundary. The lowest
score is below that of every positive lower boundary. Transferring
from the latter extremizer to the former therefore shows all supported
scores are equal, including in the one-letter case.
-/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]

variable {p μ : Law M} {L : ℝ} {N : ℕ}

theorem rough_lower (θ : Law M) (hn : 0 < N) (a : M) :
    -log (Fintype.card M) ≤ field θ N a := by
  refine (BalanceWalk.avg_const hn _).symm.le.trans (BalanceWalk.avg_mono fun i _ => ?_)
  have hb := (MonoidHeat.walk θ i).H_le_log_card univ (fun x _ => mem_univ x)
  rw [card_univ] at hb
  have h : 0 ≤ (MonoidHeat.walk θ i).E
      (fun q => -log (MonoidHeat.walk θ (i+1) (a+q))) :=
    Law.E_nonneg _ fun q => neg_nonneg.mpr
      (log_nonpos (Law.nn _ _) (Law.le_one _ _))
  linarith only [hb,h]

theorem low_score (hn : 0 < N) {x : M} (hx : 0 < p x) :
    score p μ N x ≤ log (p x) - log (μ x) + 1 := by
  have hb : p x / 2 ≤ blend p μ x := by rw [blend_apply]; linarith [μ.nn x]
  have ht := field_le (blend p μ) hn ((half_pos hx).trans_le hb)
  have hh := log_le_log (half_pos hx) hb
  rw [log_div hx.ne' two_ne_zero] at hh
  unfold score
  linarith only [ht,hh,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem high_score (hn : 0 < N) {x : M} (hx : 0 < p x)
    (h : μ x = floorMass p x) : 2 ≤ score p μ N x := by
  rw [score,h,floorMass,log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp]
  push_cast
  linarith only [rough_lower (blend p μ) hn x]

theorem mean_score (h : μ.mass ∈ box p L)
    (hm : p.H - L/2 ≤ p.E (field (blend p μ) N)) :
    -L/2 ≤ p.E (score p μ N) := by
  have ht := p.kl_nonneg μ μ.nn (fun x => (box_pos h x).mpr) μ.total.le
  unfold score
  rw [E_add,E_sub,E_mul_left,E_log]
  rw [E_sub,E_log] at ht
  linarith only [hm,ht]

theorem bottom (hn : 0 < N) (h : μ.mass ∈ box p L) : μ.E (score p μ N) ≤ 1 := by
  have ht := μ.gibbs p p.nn (fun x => (box_pos h x).mp)
  refine (μ.E_mono fun x hx => low_score (μ := μ) hn ((box_pos h x).mp hx)).trans ?_
  rw [E_add,E_const]
  rw [p.total] at ht
  linarith only [ht]

theorem equal_scores (hn : 0 < N) (hL : 4 ≤ L) (h : μ.mass ∈ box p L)
    (hm : IsMaxOn (potential p N) (box p L) μ.mass)
    (hb : p.H - L/2 ≤ p.E (field (blend p μ) N)) :
    ∃ s : ℝ, -L/2 ≤ s ∧ ∀ x, 0 < p x → score p μ N x = s := by
  let S := univ.filter fun x => 0 < p x
  have hs : S.Nonempty := by
    obtain ⟨x,hx⟩ := p.exists_pos
    exact ⟨x,mem_filter.mpr ⟨mem_univ x,hx⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image S (score p μ N) hs
  obtain ⟨b,hb',hmin⟩ := exists_min_image S (score p μ N) hs
  have htop : -L/2 ≤ score p μ N a := (mean_score h hb).trans
    (p.E_le_of_forall_le fun x hx => hmax x (mem_filter.mpr ⟨mem_univ x,hx⟩))
  have hbot : score p μ N b ≤ 1 := le_trans
    (μ.le_E_of_forall_le fun x hx => hmin x
      (mem_filter.mpr ⟨mem_univ x,(box_pos h x).mp hx⟩)) (bottom hn h)
  have h₁ : μ a < exp L * p a := by
    refine lt_of_le_of_ne (h.1.2 a) fun he => ?_
    have hpa := (mem_filter.mp ha).2
    have hu := low_score (μ := μ) hn hpa
    rw [he, log_mul (exp_pos _).ne' hpa.ne',log_exp] at hu
    linarith only [hu,htop,hL]
  have h₂ : floorMass p b < μ b := by
    refine lt_of_le_of_ne (h.1.1 b) fun he => ?_
    have hu := high_score hn (mem_filter.mp hb').2 he.symm
    linarith only [hu,hbot]
  have he := maximal_score h hm h₁ h₂
  refine ⟨_,htop,fun x hx => ?_⟩
  have hx' : x ∈ S := mem_filter.mpr ⟨mem_univ x,hx⟩
  exact le_antisymm (hmax _ hx') (he.trans (hmin _ hx'))

end LogRank.Balance
