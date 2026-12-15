module
public import LogRank.PPTSim.Flat
public import LogRank.PPTSim.Mixture

/-! Removing one uniform component reduces the support and preserves the ordering of remaining masses. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable {μ ν η : Law X} {t : ℝ}

lemma subtract_measure (ht : 0 ≤ t) (ht' : t < 1) (hle : ∀ i, t*ν i ≤ μ i) :
    ∃ η : Law X, Blend μ ν η t := by
  have hp := sub_pos.mpr ht'
  let η : Law X := {
    mass i := (μ i - t*ν i)/(1-t)
    nn i := div_nonneg (sub_nonneg.mpr (hle i)) hp.le
    total := by
      rw [← Finset.sum_div,sum_sub_distrib,← Finset.mul_sum,ν.total,μ.total,mul_one,
        div_self hp.ne'] }
  refine ⟨η,ht,ht'.le,fun i => ?_⟩
  change μ i = t*ν i + (1-t)*((μ i-t*ν i)/(1-t))
  rw [mul_div_cancel₀ _ hp.ne']
  ring

lemma Blend.residual_le (b : Blend μ ν η t) (ht : t < 1) :
    positive η ⊆ positive μ := by
  intro i hi
  rw [mem_positive] at hi ⊢
  rw [b.mix]
  exact add_pos_of_nonneg_of_pos (mul_nonneg b.lower (ν.nn _)) (mul_pos (sub_pos.mpr ht) hi)

lemma split (μ : Law X) :
    let S := positive μ
    let u := flat S (positive_nonempty μ)
    (∀ i, μ i ≤ 1/(S.card : ℝ)) ∨
      ∃ (t : ℝ) (η : Law X), t < 1 ∧ Blend μ u η t ∧ positive η ⊂ S := by
  intro S u
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image μ.mass (positive_nonempty μ)
  have hi' := (mem_positive _ _).mp hi
  let t := μ i * S.card
  have ht : 0 ≤ t := mul_nonneg hi'.le (Nat.cast_nonneg _)
  have hm : 0 < (S.card:ℝ) := card_pos_real (positive_nonempty μ)
  have he (j : X) (hj : j ∈ S) : t*u j = μ i := by
    simp only [u,flat,t,ite_eq_left hj]
    field_simp
  have hle (j : X) : t*u j ≤ μ j := by
    by_cases hj : j ∈ S
    · rw [he j hj]
      exact hmin j hj
    · simp only [u,flat,ite_eq_right hj,mul_zero]
      exact μ.nn j
  by_cases hsame : ∀ j, t*u j = μ j
  · left
    have h1 := congrArg (fun f : X → ℝ => ∑ j, f j) (funext hsame)
    simp only [← Finset.mul_sum,u.total,μ.total,mul_one] at h1
    intro j
    rw [← hsame j,h1,one_mul]
    exact flat_le _ _
  · right
    obtain ⟨j,hj⟩ := not_forall.mp hsame
    have hc := sum_lt_sum (s := univ) (fun k _ => hle k) ⟨j,mem_univ j,(hle j).lt_of_ne hj⟩
    rw [← Finset.mul_sum,u.total,μ.total,mul_one] at hc
    obtain ⟨η,b⟩ := subtract_measure ht hc hle
    refine ⟨t,η,hc,b,b.residual_le hc,fun h => ?_⟩
    have hp := mul_pos (sub_pos.mpr hc) ((mem_positive _ _).mp (h hi))
    linarith only [b.mix i,he i hi,hp]

lemma rank_residual (b : Blend μ (flat (positive μ) (positive_nonempty μ)) η t)
    (ht : t < 1) (i : X) (hi : 0 < η i) : rankOf μ i ≤ rankOf η i := by
  have hp := b.residual_le ht ((mem_positive η i).mpr hi)
  have hp' := (mem_positive μ i).mp hp
  apply Nat.cast_le.mpr
  refine card_le_card fun j hj => mem_filter.mpr ⟨mem_univ j,?_⟩
  have hh := (mem_filter.mp hj).2
  have hj' := (mem_positive μ j).mpr (hp'.trans_le hh)
  rw [b.mix i,b.mix j] at hh
  simp only [flat,ite_eq_left hp,ite_eq_left hj'] at hh
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hh) (sub_pos.mpr ht)

lemma rank_split (b : Blend μ (flat (positive μ) (positive_nonempty μ)) η t) (ht : t < 1) :
    expectedLogRank μ ≤ t * log (positive μ).card + (1-t)*expectedLogRank η := by
  rw [expectedLogRank,b.E]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ b.lower)
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.le))
  · refine Law.E_le_of_forall_le _ fun i hi => log_le_log (zero_lt_one.trans_le (rank_ge μ i)) ?_
    exact rank_le μ ((mem_positive _ _).mp ((flat_pos _ _).mp hi))
  · exact η.E_mono fun i hi =>
      log_le_log (zero_lt_one.trans_le (rank_ge μ i)) (rank_residual b ht i hi)

end LogRank.PPT.Sim
