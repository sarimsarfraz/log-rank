module
public import LogRank.Stretched.Fine

/-! Lower bound on the average coefficient norm before squaring. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem eighth_exp {u : ℝ} (hu : u ≤ -8) : exp u ≤ 1/8 := by
  have h : 8 * exp u ≤ exp 0 := absorb_exp (by linarith)
  rw [exp_zero] at h
  linarith

theorem capture (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : WeakBound η K d) (j : I) :
    1/2 ≤ ∑ s ∈ sets I D,
      ((Rows.draw η I).prob (exactSet η K d j s) - K ^ (-(1/100:ℝ))) := by
  let μ := Rows.draw η I
  let P (t) := ∃ s ∈ sets I D, exactSet η K d j s t
  have h₁ : μ.prob (fun t => D < (Rows.J η K t.1 (t.2 j)).card) ≤ 1/8 :=
    (few_J h hs hb (erase_law η I) j).trans (eighth_exp (by linarith only [h.L1]))
  have h₂ : μ.prob (fun t => ¬ good η K d Prod.fst Prod.snd t) ≤ 1/8 :=
    (irregular_bound (Rows.coupling η I) h.hk hs).trans
      (h.irregular.trans (eighth_exp (by linarith only [h.L1])))
  have h₃ : μ.prob (fun t => ¬ P t) ≤ 1/8 + 1/8 := by
    refine le_trans ?_ ((prob_or μ _ _).trans (add_le_add h₁ h₂))
    exact μ.prob_mono fun _ ht => or_iff_not_imp_left.mpr fun hn hg =>
      ht ⟨_,(mem_sets _).mpr (le_of_not_gt hn),rfl,hg⟩
  rw [prob_not] at h₃
  have h₄ : ((sets I D).card:ℝ) * K ^ (-(1/100:ℝ)) ≤ 1/8 := by
    refine (mul_le_mul (sets_card h) h.threshold (rpow_pos_of_pos h.Kpos _).le
      (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact eighth_exp (by linarith only [h.L1])
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have h₅ : μ.prob P ≤ ∑ s ∈ sets I D, μ.prob (exactSet η K d j s) :=
    prob_union μ _ _
  linarith only [h₃,h₄,h₅]

theorem mass_lower (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : ShortBound η K d) (σ : G → ℂ) (hu : ∀ a, ‖σ a‖ = 1) :
    1/4 * exp (-((D:ℝ)^2/4)) ≤ (uniform (AddChar G ℂ)).E fun χ =>
      (η.samples I).E fun x => ∑ s ∈ sets I D, ‖poly η K σ χ x s‖ := by
  obtain ⟨j⟩ : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) h.n_two)
  have ht := mul_le_mul_of_nonneg_left (capture h hs (short_to_weak hb) j)
    (by positivity : 0 ≤ 3/4 * exp (-((D:ℝ)^2/4)))
  rw [mul_sum] at ht
  have hz : 3/4 * exp (-((D:ℝ)^2/4)) * (1/2) ≤
      ∑ s ∈ sets I D, singleMass η K σ s :=
    ht.trans (sum_le_sum fun s hs' => single_lower h hb σ hu j s ((mem_sets _).mp hs'))
  apply le_trans (b := ∑ s ∈ sets I D, singleMass η K σ s) ?_
  · simp only [E_sum_finset, singleMass]
    exact le_rfl
  linarith only [hz,exp_pos (-((D:ℝ)^2/4))]

end LogRank.Stretched
