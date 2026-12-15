module
public import LogRank.MonoidRows.Increment
public import LogRank.Stretched.Scale

/-!
# Removing the regularity condition from an entropy estimate

A conditional predictor can be scored under the original law. The
expected ratio of its predicted probability to the true posterior
is at most one. This bounds the change of clipped log loss, with
the clipping level paid only on the excluded event.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {Ω G B : Type} [Fintype Ω] [Fintype G]
  (μ : Law Ω) (F : Ω → B) (Z : Ω → G)

theorem predictor_cost (ν : Law Ω) :
    μ.E (fun x => (posterior ν F x).push Z (Z x) / (posterior μ F x).push Z (Z x)) ≤ 1 := by
  rw [← E_fiber μ F (fun x y =>
    (posterior ν F x).push Z (Z y) / (posterior μ F x).push Z (Z y))
    (fun x y _ _ h => by rw [posterior_eq μ F h,posterior_eq ν F h])]
  refine μ.E_le_of_forall_le fun x _ => ?_
  let q := (posterior ν F x).push Z
  let p := (posterior μ F x).push Z
  rw [← E_push _ Z (fun z => q z / p z),E,← q.total]
  refine sum_le_sum fun a _ => ?_
  rcases (p.nn a).eq_or_lt with h|h
  · change p a * (q a / p a) ≤ q a
    rw [← h,zero_mul]
    exact q.nn _
  exact (mul_div_cancel₀ _ h.ne').le

theorem restore_truncH (R : Ω → Prop) (hR : 0 < μ.prob R) (M : ℝ) :
    truncH μ F Z M ≤ μ.prob R * truncH (μ.condition R) F Z M +
      1 + μ.prob (fun x => ¬ R x) * M := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (predictor_cost μ F Z (μ.condition R))) le_rfl)
  rw [truncH,truncH,E_condition _ _ hR,mul_div_cancel₀ _ hR.ne',prob_E μ (fun x => ¬ R x),
    ← E_mul_right,← E_add,← E_add]
  refine μ.E_mono fun x hx => ?_
  have hp := observation_pos μ F Z hx
  let ν := μ.condition R
  by_cases h : R x
  · have hq := observation_pos ν F Z ((condition_pos_iff μ R hR x).mpr ⟨hx,h⟩)
    have ht := log_le_sub_one_of_pos (div_pos hq hp)
    rw [log_div hq.ne' hp.ne'] at ht
    simp only [h,ite_true,not_true_eq_false,ite_false,zero_mul,add_zero,surprise]
    rw [← min_add_add_right]
    apply le_min
    · exact (min_le_left _ _).trans (by linarith only [ht])
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (div_pos hq hp).le)
  simp only [h,ite_false,not_false_eq_true,ite_true,one_mul,zero_add]
  exact (min_le_right _ _).trans (le_add_of_nonneg_left (div_nonneg (Law.nn _ _) hp.le))

private theorem clip_atom {x M C : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hc : 1 ≤ C) : x * (-log x) ≤ C * (x * min (-log x) M) + exp (-(C*M)) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,mul_zero,zero_add]
    exact (exp_pos _).le
  by_cases h' : -log x ≤ M
  · rw [min_eq_left h']
    exact (le_mul_of_one_le_left (mul_nonneg hx (neg_nonneg.mpr (log_nonpos hx hx'))) hc).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  rw [min_eq_right (le_of_not_ge h')]
  have h₁ := log_le_sub_one_of_pos (div_pos (exp_pos (-(C*M))) h)
  rw [log_div (exp_pos _).ne' h.ne',log_exp] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hx
  rw [mul_sub x _ 1,mul_div_cancel₀ _ h.ne'] at h₂
  linarith

theorem ordinary_le_clipped (ν : Law G) {S : Finset G} {M C : ℝ} (hc : 1 ≤ C)
    (hs : ∀ a, 0 < ν a → a ∈ S) (hcard : (S.card:ℝ) ≤ exp (C*M)) :
    ν.H ≤ C * ν.E (fun a => min (-log (ν a)) M) + 1 := by
  have h (a) (ha : a ∉ S) : ν a = 0 :=
    le_antisymm (le_of_not_gt fun h => ha (hs a h)) (ν.nn a)
  rw [H,← E_neg,E,E]
  rw [← sum_subset (subset_univ S) (fun a _ ha => by rw [h a ha,zero_mul]),
    ← sum_subset (subset_univ S) (fun a _ ha => by rw [h a ha,zero_mul])]
  have hi := sum_le_sum (s := S) fun a _ => clip_atom (M := M) (ν.nn a) (ν.le_one a) hc
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hi
  refine hi.trans (add_le_add le_rfl ?_)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  exact hcard

theorem condH_le_truncH {S : Finset G} {M C : ℝ} (hc : 1 ≤ C)
    (hs : ∀ x, 0 < μ x → Z x ∈ S) (hcard : (S.card:ℝ) ≤ exp (C*M)) :
    condH μ F Z ≤ C * truncH μ F Z M + 1 := by
  rw [condH_eq,truncH]
  have h (x) (hx : 0 < μ x) (a) (ha : 0 < (posterior μ F x).push Z a) : a ∈ S := by
    obtain ⟨y,hy,rfl⟩ := (push_pos_iff _ _ _).mp ha
    exact hs y ((posterior_pos_iff μ F hx y).mp hy).1
  have hi := μ.E_mono fun x hx => ordinary_le_clipped _ hc (h x hx) hcard
  rw [E_add,E_const,E_mul_left] at hi
  refine hi.trans_eq ?_
  simp only [E_push,surprise]
  rw [E_fiber μ F (fun x y => min (-log ((posterior μ F x).push Z (Z y))) M)
    (fun x y _ _ h => by rw [posterior_eq μ F h])]

end LogRank.MonoidRows
