module

public import LogRank.Interaction.Tensor.Large
public import LogRank.Interaction.Orbit.Budget

/-!
# A polynomial bound for the cost of fixed-factor tests

The parameter t bounds the noise surprise, the logarithm of the
sum of the two fixed degrees and the logarithm of the order limit.
At most 3t is spent per nonterminal stage.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open Solvable Real

def partialCost (t : ℝ) (n : ℕ) := 10^24 * t^12 + 6*t*log n

variable {d R n m : ℕ} {t : ℝ}

lemma small_order (ht : 1 ≤ t) (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hd' : log d ≤ t) (hR' : log R ≤ t) :
    orderCost (sectionLimit t d R) d ≤ 10^24 * t^12 := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hd0 := log_natCast_nonneg d
  have hs := sectionLimit_nn t d R ht hd hR
  have hdet := detectorBudget_le ht (Nat.one_le_cast.mpr hd) (Nat.one_le_cast.mpr hR)
    le_rfl hd' hR'
  have hl : sectionLimit t d R ≤ 5*10^10 * t^5 := by
    unfold sectionLimit
    linarith only [hdet,hR',ht0,le_self_pow₀ ht (show 5 ≠ 0 by decide)]
  have hh : sectionLimit t d R * (1 + 4 * log d) ≤ 25*10^10*t^6 := by
    have hx : 1 + 4 * log d ≤ 5*t := by linarith
    exact (mul_le_mul hl hx (by positivity) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ (25*10^10*t^6) + 2*(25*10^10*t^6)^2 := by
      unfold orderCost
      dsimp
      exact add_le_add hh (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hh 2) zero_le_two)
    _ ≤ _ := by linarith only [pow_le_pow_right₀ ht (show 6 ≤ 12 by decide),show 0 ≤ t^12 by positivity]

lemma index_cost (hn : 0 < n) (hm : 0 < m) (h : log ((n+m:ℕ):ℝ) ≤ t) :
    log (n:ℝ) ≤ t ∧ log (m:ℝ) ≤ t :=
  ⟨(log_mono_nat hn (Nat.le_add_right n m)).trans h,
    (log_mono_nat hm (Nat.le_add_left m n)).trans h⟩

lemma spend (ht : 1 ≤ t) {k i : ℕ} (hk : 2 ≤ k) (hi : 0 < i) (hd : k*i = n) :
    3*t + partialCost t i ≤ partialCost t n := by
  have hk' : 0 < k := by omega
  have hl := half_le_log_two.trans (by simpa using log_mono_nat (by decide : 0 < 2) hk)
  rw [partialCost,partialCost,← hd,Nat.cast_mul,log_mul
    (Nat.cast_ne_zero.mpr hk'.ne') (Nat.cast_ne_zero.mpr hi.ne')]
  linarith only [mul_le_mul_of_nonneg_left hl (zero_le_one.trans ht)]

lemma partialCost_le (ht : 1 ≤ t) (hn : log n ≤ t) :
    partialCost t n ≤ 2*10^24*t^12 := by
  have h : t*log n ≤ t^12 :=
    (mul_le_mul_of_nonneg_left hn (zero_le_one.trans ht)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ ht (by decide))
  unfold partialCost
  linarith only [h, show 0 ≤ t^12 by positivity]

variable {G : Type} [Group G] [Finite G]

lemma log_inf_map (M J : Subgroup G) (K : Subgroup J) :
    log ((M ⊓ K.map J.subtype).index:ℝ) ≤
      log (M.index:ℝ) + (log (K.index:ℝ) + log (J.index:ℝ)) := by
  refine (log_mono_nat Subgroup.index_pos Subgroup.index_inf_le).trans_eq ?_
  have hM : 0 < M.index := Subgroup.index_pos
  have hJ : 0 < J.index := Subgroup.index_pos
  have hK : 0 < K.index := Subgroup.index_pos
  rw [Subgroup.index_map_subtype,Nat.cast_mul,Nat.cast_mul,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]

lemma spend_index (hn : 0 < n) (hm : 0 < m)
    (h : log ((n+m:ℕ):ℝ) ≤ t) {M : Subgroup G} (hM : M.index ≤ n*m) :
    log (M.index:ℝ) ≤ 2*t := by
  obtain ⟨h₁,h₂⟩ := index_cost hn hm h
  refine (log_mono_nat Subgroup.index_pos hM).trans ?_
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),two_mul]
  exact add_le_add h₁ h₂

lemma spend_all (ht : 1 ≤ t) (hn : 0 < n) (hm : 0 < m)
    (h : log ((n+m:ℕ):ℝ) ≤ t) {M J : Subgroup G} (hM : M.index ≤ n*m)
    {i : ℕ} (hj : 2 ≤ J.index) (hi : 0 < i) (hd : J.index*i = n)
    {K : Subgroup J} (hK : log K.index ≤ partialCost t i) :
    log ((M ⊓ K.map J.subtype).index:ℝ) ≤ partialCost t n := by
  have hJ : log J.index ≤ t := (log_mono_nat Subgroup.index_pos
    ((Nat.le_mul_of_pos_right J.index hi).trans_eq hd)).trans (index_cost hn hm h).1
  linarith only [log_inf_map M J K,hK,hJ,spend_index hn hm h hM,spend ht hj hi hd]

end LogRank.Interaction.Tensor
