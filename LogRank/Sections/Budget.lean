module
public import LogRank.Sections.Estimate
public import LogRank.Interaction.Tensor.Budget

/-! Costs of ordinary tests for a pair of fixed factors. -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open Interaction Interaction.Tensor
variable {t D : ℝ} {d R n k i : ℕ}

lemma level_bound (ht : 1 ≤ t) (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hd' : log d ≤ t) (hR' : log R ≤ t) : sectionLimit t d R ≤ 5*10^10*t^5 := by
  have hdet := detectorBudget_le ht (Nat.one_le_cast.mpr hd) (Nat.one_le_cast.mpr hR)
    le_rfl hd' hR'
  unfold sectionLimit
  linarith only [hdet,hR',ht,le_self_pow₀ ht (show 5 ≠ 0 by decide)]

lemma level_add (ht : 1 ≤ t) (hD : D ≤ 5*10^10*t^5) :
    D+t ≤ 6*10^10*t^5 := by
  linarith only [hD,ht,le_self_pow₀ ht (show 5 ≠ 0 by decide)]

lemma order_cost (ht : 1 ≤ t) (hd : log d ≤ t) (hD : 0 ≤ D)
    (hh : D ≤ 5*10^10*t^5) : cost D t (32*t^2) d ≤ 10^27*t^14 := by
  have ht0 := zero_le_one.trans ht
  have hd0 := log_natCast_nonneg d
  have hf : D * (1 + 4 * log d) ≤ 25*10^10*t^6 :=
    (mul_le_mul hh (by linarith only [hd,ht] : 1 + 4*log d ≤ 5*t)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hg : 32*t^2*(D+t) ≤ 192*10^10*t^7 :=
    (mul_le_mul_of_nonneg_left (level_add ht hh)
      (by positivity : 0 ≤ 32*t^2)).trans_eq (by ring)
  have h : D * (1 + 4 * log d) + 32*t^2*(D+t) ≤ 3*10^12*t^7 := by
    linarith only [hf,hg,pow_le_pow_right₀ ht (show 6 ≤ 7 by decide),show 0 ≤ t^7 by positivity]
  unfold cost
  dsimp
  refine (add_le_add h (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 2) zero_le_two)).trans ?_
  linarith only [pow_le_pow_right₀ ht (show 7 ≤ 14 by decide),show 0 ≤ t^14 by positivity]

lemma gate_cost (ht : 1 ≤ t) (hd : log d ≤ t) (hd' : 1 ≤ d)
    (hh : D ≤ 5*10^10*t^5) {L : Subgroup Q} [Finite Q]
    (hL : log (Nat.card L:ℝ) ≤ D+t) (ho : ((orbit L).card:ℝ) ≤ 4*(d:ℝ)^2) :
    log ((centralizer (L : Set Q)).index:ℝ) ≤ 10^23*t^10 := by
  have hp := Finset.card_pos.mpr (show (orbit L).Nonempty from ⟨L,orbit_self _⟩)
  have he : log ((orbit L).card:ℝ) ≤ 6*t := by
    refine (log_le_log (Nat.cast_pos.mpr hp) ho).trans ?_
    rw [log_mul (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd'))),log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),ht,hd]
  have hc := hL.trans (level_add ht hh)
  refine (centralizer_bound L).trans ((add_le_add he (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) hc 2) zero_le_two)).trans ?_)
  linarith only [le_self_pow₀ ht (show 10 ≠ 0 by decide),ht]

def budget (t : ℝ) (n : ℕ) : ℝ := 10^27*t^14 + 10^25*t^10*log n

lemma budget_le (ht : 1 ≤ t) (hn : log n ≤ t) :
    budget t n ≤ 2*10^27*t^14 := by
  have h : t^10*log n ≤ t^11 :=
    (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ t^10)).trans_eq (by ring)
  unfold budget
  linarith only [h,pow_le_pow_right₀ ht (show 11 ≤ 14 by decide),show 0 ≤ t^14 by positivity]

lemma next_budget (ht : 1 ≤ t) (hk : 2 ≤ k) (hi : 0 < i) (hn : k*i = n) :
    10^23*t^10 + (budget t i + t) ≤ budget t n := by
  have hk' : 0 < k := by omega
  have hl := Interaction.Solvable.half_le_log_two.trans
    (by simpa using log_nat_mono (by decide : 0 < 2) hk)
  rw [budget,budget,← hn,Nat.cast_mul,log_mul
    (Nat.cast_ne_zero.mpr hk'.ne') (Nat.cast_ne_zero.mpr hi.ne')]
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ t^10),
    le_self_pow₀ ht (show 10 ≠ 0 by decide),ht]

end LogRank.Sections
