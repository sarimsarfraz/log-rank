module
public import LogRank.Heat.Pinsker
public import LogRank.ScaleTransfer.Operators

/-! A finite coupling that leaves the common mass unchanged. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open scoped Classical

variable {Ω : Type} [Fintype Ω]

structure Coupled (p q : Law Ω) (w : Law (Ω × Ω)) : Prop where
  left : ∀ f : Ω → ℝ, w.E (fun x => f x.1) = p.E f
  right : ∀ f : Ω → ℝ, w.E (fun x => f x.2) = q.E f
  same : ∀ x, min (p x) (q x) ≤ w (x,x)

theorem maximal (p q : Law Ω) : ∃ w : Law (Ω × Ω), Coupled p q w := by
  let s (x : Ω) := min (p x) (q x)
  let P (x : Ω) := p x - s x
  let Q (x : Ω) := q x - s x
  let t := 1-∑ x, s x
  have hp (x : Ω) : 0 ≤ P x := sub_nonneg.mpr (min_le_left _ _)
  have hq (x : Ω) : 0 ≤ Q x := sub_nonneg.mpr (min_le_right _ _)
  have hp' : ∑ x, P x = t := by simp only [P,sum_sub_distrib,p.total,t]
  have hq' : ∑ x, Q x = t := by simp only [Q,sum_sub_distrib,q.total,t]
  have ht : 0 ≤ t := (sum_nonneg (s := univ) (fun x _ => hp x)).trans_eq hp'
  let c (x y : Ω) := (if x = y then s x else 0) + P x * Q y / t
  have hc (x y : Ω) : 0 ≤ c x y := by
    refine add_nonneg ?_ (div_nonneg (mul_nonneg (hp _) (hq _)) ht)
    split
    · exact le_min (p.nn _) (q.nn _)
    · exact le_rfl
  have h₁ (x : Ω) : ∑ y, c x y = p x := by
    simp only [c,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← sum_div,← mul_sum,hq']
    by_cases hz : t = 0
    · have h := (sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp (hp'.trans hz) x (mem_univ x)
      rw [h,zero_mul,zero_div,add_zero]
      exact (sub_eq_zero.mp h).symm
    rw [mul_div_cancel_right₀ _ hz]
    exact add_sub_cancel _ _
  have h₂ (y : Ω) : ∑ x, c x y = q y := by
    simp only [c,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_div,← sum_mul,hp']
    by_cases hz : t = 0
    · have h := (sum_eq_zero_iff_of_nonneg (fun y _ => hq y)).mp (hq'.trans hz) y (mem_univ y)
      rw [h,mul_zero,zero_div,add_zero]
      exact (sub_eq_zero.mp h).symm
    rw [mul_div_cancel_left₀ _ hz]
    exact add_sub_cancel _ _
  let w : Law (Ω × Ω) :=
    ⟨fun z => c z.1 z.2,fun z => hc _ _,by rw [Fintype.sum_prod_type]; simp only [h₁,p.total]⟩
  refine ⟨w,?_,?_,?_⟩
  · intro f
    rw [Law.E,Fintype.sum_prod_type]
    simp only [w,← sum_mul,h₁]
    rfl
  · intro f
    rw [Law.E,Fintype.sum_prod_type,sum_comm]
    simp only [w,← sum_mul,h₂]
    rfl
  · intro x
    change s x ≤ c x x
    simp only [c,ite_true]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hp _) (hq _)) ht)

variable {p q : Law Ω} {w : Law (Ω × Ω)}

lemma Coupled.mismatch (h : Coupled p q w) (hac : p.AC q) :
    w.prob (fun x => x.1 ≠ x.2) ≤ 2*√(p.KL q) := by
  have ht : w.prob (fun x => x.1 ≠ x.2) = 1-∑ x, w (x,x) := by
    rw [← w.total,Fintype.sum_prod_type,Law.prob,Fintype.sum_prod_type,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by
      have hx : w (x,x) = ∑ y, if x = y then w (x,y) else 0 := by simp
      rw [hx,← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h]
  rw [ht,← p.total,← sum_sub_distrib]
  have hs : (∑ x, |p x-q x|)^2 ≤ 4*p.KL q :=
    Heat.pinsker _ _ p.nn q.nn p.total q.total hac
  refine le_trans (b := ∑ x, |p x-q x|) ?_ (le_of_sq_le_sq ?_ (by positivity))
  · refine sum_le_sum fun x _ => ?_
    exact (sub_le_sub_left (h.same x) _).trans (by
      rcases le_total (p x) (q x) with hp|hq
      · rw [min_eq_left hp,sub_self]; exact abs_nonneg _
      rw [min_eq_right hq]; exact le_abs_self _)
  rw [mul_pow,sq_sqrt (KL_nonneg hac)]
  norm_num
  exact hs

end LogRank.TangentArity.Transport

