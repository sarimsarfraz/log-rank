module
public import LogRank.DyadicRestrict.Projection

/-!
# A quotient drop estimate for the log partition function and the tilted law
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

open Park
variable {A : Type} [Fintype A] [AddCommGroup A]
    {p w : Law A} {N T : ℕ} {ε δ η τ : ℝ}

/-- The loss of the partition function divided by its original value. -/
def charge (U : AddSubgroup A) (p w : Law A) (N : ℕ) : ℝ :=
  (tilt p w N).E (fun a => 1 - exp (-drop U w N a))

lemma charge_nonneg (U : AddSubgroup A) (p : Law A) (hw : ∀ x, 0 < w x) (N : ℕ) :
    0 ≤ charge U p w N :=
  (tilt p w N).E_nonneg fun a =>
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (drop_nonneg U hw _ a)))

lemma charge_eq (U : AddSubgroup A) (p w : Law A) (N : ℕ) :
    charge U p w N = 1 - Z (proj U p) (proj U w) N / Z p w N := by
  rw [charge,E_sub,E_const]
  congr 1
  conv_rhs =>
    lhs
    rw [Z,proj,E_push]
  rw [E,E,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [tilt_apply,div_mul_eq_mul_div,mul_assoc,← exp_add,drop,neg_sub,add_sub_cancel]

/-- All parts of the decrease are nonnegative. -/
theorem quotient_charge (U : AddSubgroup A) (p w : Law A) (N T : ℕ) (ε : ℝ) :
    ε / 2 * Park.hidden (w.walk (topTime N)) U +
      ε / (2 * (T:ℝ)) * Park.hidden ((w.walk (topTime N)).walk T) U +
      charge U p w N ≤
    potential p w N T ε - potential (proj U p) (proj U w) N T ε := by
  have hp := Z_pos (proj U p) (proj U w) N
  have hq := Z_pos p w N
  have hu := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at hu
  rw [← fee_proj,charge_eq,potential,potential]
  linarith only [hu]

private lemma charged_tail {x : ℝ} (hx : 1/4 ≤ x) : 1 ≤ 8 * (1-exp (-x)) := by
  have hu : 1 + (1/4:ℝ) ≤ exp x := by linarith only [hx,add_one_le_exp x]
  rw [exp_neg, ← one_div]
  have hb : 1 / exp x ≤ 1 / (1 + 1/4) :=
    one_div_le_one_div_of_le (by norm_num) hu
  linarith

theorem thin_of_charge (U : AddSubgroup A) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hh : Park.hidden (w.walk (topTime N)) U ≤ 1/8) (hc : charge U p w N ≤ δ/8) :
    Thin (tilt p w N) U δ := by
  let s := univ.filter fun a => drop U w N a < 1/4
  refine ⟨s,?_,?_⟩
  · intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    by_contra hn'
    linarith only [drop_pair U hw hn hn' he,hh,ha',hb']
  · have hu : 1 ≤ 8 * charge U p w N + ∑ a ∈ s, tilt p w N a := by
      rw [← (tilt p w N).total,charge,E,mul_sum]
      unfold s
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      have hp := (tilt p w N).nn a
      split
      · exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
          (mul_nonneg hp (sub_nonneg.mpr (exp_le_one_iff.mpr
            (neg_nonpos.mpr (drop_nonneg U hw _ a))))))
      · next ht =>
          linarith only [mul_le_mul_of_nonneg_left (charged_tail (not_lt.mp ht)) hp]
    linarith only [hc,hu]

theorem quotient_tests (U : AddSubgroup A) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (ht : 1 ≤ T) (he : 0 < ε)
    (hτ : τ ≤ ε/16) (hδ : τ ≤ δ/8) (hη : τ ≤ ε / (2*(T:ℝ)) * η)
    (h : potential p w N T ε ≤ potential (proj U p) (proj U w) N T ε + τ) :
    Thin (tilt p w N) U δ ∧ Park.hidden ((w.walk (topTime N)).walk T) U ≤ η := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have ht'' : 0 < ε / (2*(T:ℝ)) := by positivity
  have hh := quotient_charge U p w N T ε
  have h₁ := mul_nonneg (show 0 ≤ ε/2 by positivity)
    (hidden_nn U (w.walk (topTime N)))
  have h₂ := mul_nonneg ht''.le (hidden_nn U ((w.walk (topTime N)).walk T))
  have h₃ := charge_nonneg U p hw N
  constructor
  · refine thin_of_charge U hw hn ?_ ?_
    · apply le_of_mul_le_mul_left _ (show 0 < ε/2 by positivity)
      linarith only [hτ,h,hh,h₂,h₃]
    · linarith only [hδ,h,hh,h₁,h₂]
  · apply le_of_mul_le_mul_left _ ht''
    linarith only [hη,h,hh,h₁,h₃]

end LogRank.Dyadic
