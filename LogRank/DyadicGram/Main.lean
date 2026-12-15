module
public import LogRank.DyadicGram.Sparse

/-!
# Weighted affine overlaps from the sparse operator estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Gram
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {r N T : ℕ} {K L : ℝ} {p w μ : Law G}

lemma affinity_nn (μ : Law G) (t : G) : 0 ≤ μ.affinity t :=
  sum_nonneg fun _ _ => by positivity

lemma affinity_le_one (μ : Law G) (t : G) : μ.affinity t ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun a => √(μ a)) (fun a => √(μ (a-t)))
  have hs : ∑ a, μ (a-t) = 1 := by
    rw [← sum_shift t (fun a => μ (a-t))]
    simp only [add_sub_cancel_left,total]
  simp only [sq_sqrt (μ.nn _),total,hs] at h
  change (μ.affinity t)^2 ≤ 1*1 at h
  nlinarith only [h]

lemma Restricted.affinity (h : Restricted (off w N) r K) (hK : 0 ≤ K)
    (hs : (univ.filter fun a => 0 < μ a).card ≤ r) :
    ∑ t ∈ univ.erase 0, exp (-price w N t) * μ.affinity t ≤ K := by
  let f := fun x => √(μ x)
  have hx : sq f = 1 := by simp only [sq,f,sq_sqrt (μ.nn _),total]
  have hf (x : G) (hx : f x ≠ 0) : x ∈ univ.filter (fun a => 0 < μ a) :=
    mem_filter.mpr ⟨mem_univ _,sqrt_pos.mp ((sqrt_nonneg _).lt_of_ne (Ne.symm hx))⟩
  have ht := h _ hs f hf
  have hc : (∑ x, f x * step (off w N) f x)^2 ≤ sq f * sq (step (off w N) f) :=
    sum_mul_sq_le_sq_mul_sq univ _ _
  rw [hx,one_mul] at hc
  rw [hx,mul_one] at ht
  have hg : ∑ x, f x * step (off w N) f x ≤ K := by nlinarith only [hc,ht,hK]
  refine le_trans (le_of_eq ?_) hg
  simp only [step,mul_sum]
  rw [sum_comm (f := fun x t => f x * (off w N t * f (x-t))),
    ← sum_erase_add _ _ (mem_univ (0:G))]
  simp only [off,Moments.cut,↓reduceIte,zero_mul,mul_zero,sum_const_zero,add_zero]
  refine sum_congr rfl fun t ht => ?_
  rw [Law.affinity,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ite_eq_right (mem_erase.mp ht).1]
  unfold f
  ring

theorem Restricted.affinity_sq (h : Restricted (off w N) r K) (hK : 0 ≤ K)
    (hs : (univ.filter fun a => 0 < μ a).card ≤ r) :
    ∑ t ∈ univ.erase 0, exp (-price w N t) * (μ.affinity t)^2 ≤ K := by
  refine (sum_le_sum fun t _ => ?_).trans (h.affinity hK hs)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (affinity_nn μ _) (affinity_le_one μ _)) (exp_pos _).le

/-- Simultaneous estimate on every sparse input and every sparse probability law.
The support can be unrelated to that of either the reference law or the tilt. -/
theorem sparse_gram (hreg : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hm : Minimum p w N T (1/L^10))
    (hn : 1 ≤ N) (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (ht' : (T:ℝ) ≤ 2*L^16)
    (hr : 2 ≤ r) (hl : log (2*(r:ℝ)) ≤ L)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r) :
    (∀ (S : Finset G), S.card ≤ r → ∀ f : G → ℝ, (∀ x, f x ≠ 0 → x ∈ S) →
      (∑ x, (∑ a, (if x = a then 0 else exp (-price w N (x+a))) * f a)^2) ≤
        (96*log (2*(r:ℝ))/L)^2 * ∑ x, f x^2) ∧
    (∀ μ : Law G, (univ.filter fun a => 0 < μ a).card ≤ r →
      (∑ t ∈ univ.erase 0, exp (-price w N t) * μ.affinity t ≤ 96*log (2*(r:ℝ))/L) ∧
      (∑ t ∈ univ.erase 0, exp (-price w N t) * (μ.affinity t)^2 ≤ 96*log (2*(r:ℝ))/L)) := by
  have h := minimal hreg hb hm hn hL htop ht ht' hr hl hs
  have hk := (rate_pos hr hL).le
  refine ⟨?_,fun μ hμ => ⟨h.affinity hk hμ,h.affinity_sq hk hμ⟩⟩
  intro S hS f hf
  simpa only [sq,off_apply hb,rate] using h S hS f hf

theorem tilt_affinity (hreg : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hm : Minimum p w N T (1/L^10))
    (hn : 1 ≤ N) (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (ht' : (T:ℝ) ≤ 2*L^16)
    (hr : 2 ≤ r) (hl : log (2*(r:ℝ)) ≤ L)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r) :
    ∑ t ∈ univ.erase 0, exp (-price w N t) * ((tilt p w N).affinity t)^2 ≤
      96*log (2*(r:ℝ))/L :=
  (minimal hreg hb hm hn hL htop ht ht' hr hl hs).affinity_sq
    (rate_pos hr hL).le (by simpa only [tilt_pos_iff])

end LogRank.Dyadic.Gram

#print axioms LogRank.Dyadic.Gram.sparse_gram
#print axioms LogRank.Dyadic.Gram.tilt_affinity
