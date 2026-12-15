module
public import LogRank.MarkedRows.ShortList

/-!
# A direct two-list entropy estimate

Pay the logarithmic size of a short prediction list on success and
that of the full support on failure. The additive constant is two
nats, from applying the scalar logarithm bound separately to each list.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat Finset Real
open scoped Classical

variable {Ω A B : Type} [Fintype Ω] [Fintype A] {M N : ℝ}

private lemma atom_price {p : ℝ} (hp : 0 ≤ p) (M : ℝ) :
    p * (-log p) ≤ p * M + exp (-M) := by
  rcases hp.eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul,zero_add]
    exact (exp_pos _).le
  have h := log_le_sub_one_of_pos (div_pos (exp_pos (-M)) he)
  rw [log_div (exp_pos _).ne' he.ne',log_exp] at h
  have h' := mul_le_mul_of_nonneg_left h hp
  rw [mul_sub p _ 1,mul_div_cancel₀ _ he.ne'] at h'
  linarith only [h',hp]

private lemma price_sum {s : Finset A} (h : (s.card:ℝ) ≤ exp M) :
    ∑ a, (if a ∈ s then exp (-M) else 0) ≤ 1 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,exp_neg,
    ← div_eq_mul_inv,div_le_one (exp_pos _)]
  exact h

lemma list_entropy (ν : Law A) (B S : Finset A) (hm : 0 ≤ M)
    (hb : (B.card:ℝ) ≤ exp M) (hs : (S.card:ℝ) ≤ exp N)
    (h : ∀ a, 0 < ν a → a ∈ S) :
    ν.H ≤ M + 2 + ν.prob (fun a => a ∉ B) * N := by
  have ha (a) : ν a * (-log (ν a)) ≤
      ν a * M + (if a ∈ B then exp (-M) else 0) +
       (if a ∈ S then exp (-N) else 0) + (if a ∉ B then ν a else 0)*N := by
    by_cases hx : a ∈ B
    · simp only [hx,ite_true,not_true_eq_false,ite_false,zero_mul,add_zero]
      exact (atom_price (ν.nn _) _).trans (le_add_of_nonneg_right (by split <;> positivity))
    by_cases hy : a ∈ S
    · simp only [hx,hy,ite_false,ite_true,not_false_eq_true,add_zero]
      linarith only [atom_price (ν.nn a) N,mul_nonneg (ν.nn a) hm]
    have hz := le_antisymm (le_of_not_gt fun ha => hy (h _ ha)) (ν.nn a)
    simp [hz,hx,hy]
  have ht := sum_le_sum (s := univ) fun a _ => ha a
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,ν.total,one_mul,
    ← sum_mul] at ht
  rw [H,← E_neg,E,prob]
  refine ht.trans (add_le_add ?_ ?_)
  · linarith only [price_sum hb,price_sum hs]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a ∈ B <;> simp [h]

theorem list_condH (μ : Law Ω) (F : Ω → B) (Z : Ω → A)
    (book : B → Finset A) (S : Finset A) (hm : 0 ≤ M)
    (hb : ∀ b, ((book b).card:ℝ) ≤ exp M) (hs : (S.card:ℝ) ≤ exp N)
    (h : ∀ x, 0 < μ x → Z x ∈ S) :
    condH μ F Z ≤ M + 2 + μ.prob (fun x => Z x ∉ book (F x)) * N := by
  rw [condH_eq]
  have hz (x) (hx : 0 < μ x) (a : A) (ha : 0 < (posterior μ F x).push Z a) : a ∈ S := by
    obtain ⟨y,hy,rfl⟩ := (push_pos_iff _ _ _).mp ha
    exact h y ((posterior_pos_iff μ F hx y).mp hy).1
  have ht := μ.E_mono fun x hx => list_entropy _ (book (F x)) S hm (hb _) hs (hz x hx)
  rw [E_add,E_const,E_mul_right] at ht
  refine ht.trans_eq ?_
  congr 2
  simp only [prob_E,E_push]
  exact E_fiber μ F (fun x y => @ite ℝ (Z y ∉ book (F x)) (Classical.propDecidable _) 1 0)
    (fun x y _ _ h => by rw [h])

end LogRank.MarkedRows
