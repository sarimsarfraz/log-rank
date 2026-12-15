module
public import LogRank.LocalRecord.Prediction

/-!
# Comparing two completion laws

Expose a label and a view, or just the view. Among R possible
labels, the total mass of fibers below relative size δ is at most
δR. Above that size the joint density costs at most 1/δ.
-/
@[expose] public section
noncomputable section
namespace LogRank.LocalRecord
open Entropy Entropy.Law Finset Real Heat
open Stretched (prob_or prob_mono_on prob_push prob_union_le absorb_exp)
open scoped Classical

variable {Ω A V : Type} [Fintype Ω] [Fintype A] [Fintype V]
    (ν : Law Ω) (F : Ω → A × V) (W : Ω → V) (B : V → Finset A)
    {δ R : ℝ}

def cheap (δ : ℝ) (r : A × V) : Prop :=
  r.1 ∈ B r.2 ∧ ν.push F r ≤ δ * ν.push W r.2

theorem cheap_price (hd : 0 < δ) (hB : ∀ v, ((B v).card:ℝ) ≤ R) :
    ν.prob (fun x => cheap ν F W B δ (F x)) ≤ δ * R := by
  rw [← prob_push ν F (cheap ν F W B δ),prob,Fintype.sum_prod_type,sum_comm]
  calc
    _ ≤ ∑ v, R * (δ * ν.push W v) := by
      refine sum_le_sum fun v _ => ?_
      calc
        _ ≤ ∑ a, if a ∈ B v then δ * ν.push W v else 0 := by
          refine sum_le_sum fun a _ => ?_
          by_cases h : cheap ν F W B δ (a,v)
          · rw [ite_eq_left h,ite_eq_left h.1]
            exact h.2
          rw [ite_eq_right h]
          split
          · exact mul_nonneg hd.le (Law.nn _ _)
          exact le_rfl
        _ ≤ _ := by
          rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hB _) (mul_nonneg hd.le (Law.nn _ _))
    _ = _ := by rw [← mul_sum,← mul_sum,(ν.push W).total,mul_one,mul_comm]

theorem above {x y : Ω} (h : 0 < copies ν F (x,y))
    (hw : W y = W x) (hr : δ * ν.push W (W x) ≤ ν.push F (F x)) :
    δ * copies ν F (x,y) ≤ copies ν W (x,y) := by
  obtain ⟨hx,hy,he⟩ := copies_pos ν F h
  have hf := hx.trans_le (ν.le_push F _)
  have hv := hx.trans_le (ν.le_push W _)
  change δ * (ν x * posterior ν F x y) ≤ ν x * posterior ν W x y
  rw [posterior_apply ν F hx,posterior_apply ν W hx,ite_eq_left he,ite_eq_left hw,
    ← push_eq_prob,← push_eq_prob,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hx.le
  rw [← mul_div_assoc,div_le_div_iff₀ hf hv]
  calc
    _ = ν y * (δ * ν.push W (W x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr hy.le

theorem comparison (hd : 0 < δ) (hB : ∀ v, ((B v).card:ℝ) ≤ R)
    (P Q : Ω × Ω → Prop)
    (hp : ∀ z, 0 < copies ν F z → P z →
      (F z.1).1 ∈ B (F z.1).2 ∧ (F z.1).2 = W z.1 ∧ W z.2 = W z.1 ∧ Q z) :
    (copies ν F).prob P ≤ δ * R + δ⁻¹ * (copies ν W).prob Q := by
  let C x := cheap ν F W B δ (F x)
  have h₁ : (copies ν F).prob (fun z => C z.1) ≤ δ * R :=
    (copies_fst ν F C).le.trans (cheap_price ν F W B hd hB)
  have h₂ : (copies ν F).prob (fun z => P z ∧ ¬ C z.1) ≤ δ⁻¹ * (copies ν W).prob Q := by
    rw [le_inv_mul_iff₀ hd,prob,prob,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rcases ((copies ν F).nn z).eq_or_lt with hz|hz
    · rw [← hz,ite_self,mul_zero]
      split <;> simp [Law.nn]
    by_cases ht : P z ∧ ¬ C z.1
    · obtain ⟨ha,hv,hw,hq⟩ := hp _ hz ht.1
      rw [ite_eq_left ht,ite_eq_left hq]
      exact above ν F W hz hw (le_of_not_ge fun he => ht.2 ⟨ha,by rwa [hv]⟩)
    rw [ite_eq_right ht,mul_zero]
    split <;> simp [Law.nn]
  refine le_trans ((copies ν F).prob_mono ?_) ((prob_or _ _ _).trans (add_le_add h₁ h₂))
  exact fun z hz => or_iff_not_imp_left.mpr fun hx => ⟨hz,hx⟩

end LogRank.LocalRecord
