module
public import LogRank.PPTSim.Order
public import LogRank.PPTSim.Charge

/-! Uniform laws on sets of labels and the entropy charge for one such law. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def positive (μ : Law X) := univ.filter (fun x => 0 < μ x)

lemma positive_nonempty (μ : Law X) : (positive μ).Nonempty := by
  obtain ⟨i,hi⟩ := μ.exists_pos
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

lemma mem_positive (μ : Law X) (x : X) : x ∈ positive μ ↔ 0 < μ x := by
  simp [positive]

def flat (S : Finset X) (h : S.Nonempty) : Law X where
  mass x := if x ∈ S then 1/(S.card:ℝ) else 0
  nn x := by split <;> positivity
  total := by
    have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,one_div,
      mul_inv_cancel₀ hp.ne']

variable {S : Finset X} {μ : Law X}

omit [Fintype X] in
lemma card_pos_real {S : Finset X} (h : S.Nonempty) : 0 < (S.card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr h)

lemma flat_le (h : S.Nonempty) (x : X) : flat S h x ≤ 1/(S.card:ℝ) := by
  simp only [flat]
  split <;> first | exact le_rfl | positivity

lemma flat_pos (h : S.Nonempty) (x : X) : 0 < flat S h x ↔ x ∈ S := by
  have hp := card_pos_real h
  by_cases hx : x ∈ S <;> simp [flat,hx,hp]

lemma flat_E (h : S.Nonempty) (f : X → ℝ) :
    (flat S h).E f = (1/(S.card:ℝ)) * ∑ x ∈ S, f x := by
  simp only [Law.E,flat,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,Finset.mul_sum]

lemma rank_le (μ : Law X) {x : X} (hx : 0 < μ x) :
    rankOf μ x ≤ (positive μ).card := by
  apply Nat.cast_le.mpr
  exact card_le_card fun y hy => (mem_positive _ _).mpr (hx.trans_le (mem_filter.mp hy).2)

lemma expected_le (μ : Law X) : expectedLogRank μ ≤ log (positive μ).card :=
  μ.E_le_of_forall_le fun x hx => log_le_log (zero_lt_one.trans_le (rank_ge μ x)) (rank_le μ hx)

variable [DecidableEq I] [DecidableEq J] {ρ : X → State I} {σ : X → State J} {γ : ℝ}
    {T : Mat (I × J)}

lemma uniform_cost (hp : ProductBound) (ht : Measurement T) (hγ : 0 < γ)
    (hs : Separated (discrepancy ρ σ T) γ)
    {n : ℕ} (hn : 1 ≤ n) (hμ : ∀ i, μ i ≤ 1/(n:ℝ)) :
    log n ≤ 4*charge J γ*holevo μ ρ := by
  rcases eq_or_lt_of_le hn with he|hg
  · rw [← he,Nat.cast_one,log_one]
    exact mul_nonneg (mul_nonneg (by norm_num) (charge_nn _ _)) (holevo_nn _ _)
  obtain ⟨p,hc,hm,hi⟩ := couple hp μ ht hγ hs
  rw [mul_assoc]
  exact (info_lower hg hμ hc hm).trans (mul_le_mul_of_nonneg_left hi (by norm_num))

end LogRank.PPT.Sim
