module

public import LogRank.MultiplicativeWalk.Exchange

/-!
# Multiplicative paths reduce communication to a smaller rank
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Fractional Real

def cost (B R m h : ℕ) := B + 1 + (m+h) * (2*Nat.clog 2 (R+1)+1)

lemma cost_step (B R m h : ℕ) :
    cost B R (m+1) (h+1) = cost B R (m+1) h + 1 +
      Nat.clog 2 (R+1) + Nat.clog 2 (R+1) := by
  unfold cost
  ring

variable [Fintype I] [Fintype X]

/-- Every Alice step spends one factor 1−δ. Every Bob step spends
one factor 2δ and decreases the allowable number of omissions. -/
theorem recurse (χ : I → X → Bool) {u δ : ℝ} {B : ℕ}
    (ht : Terminal u B) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (f : X → Y → Bool) (S : Finset X) (T : Finset Y)
    (V : Submodule ℝ (X → ℝ)) (m h : ℕ)
    (hp : ∀ y ∈ T, Defend χ (fun x => f x y) h S V)
    (hm : (1-δ)^m * finrank ℝ V < 1)
    (hu : (2*δ)^h * finrank ℝ V ≤ u) :
    On f S T (cost B (Fintype.card I) m h) := by
  have h₁ : 0 ≤ 1-δ := by linarith
  have h₂ : 0 ≤ 2*δ := by positivity
  have end_case (he : (finrank ℝ V:ℝ) ≤ u) :
      On f S T (cost B (Fintype.card I) m h) :=
    (terminal_on ht he hp).mono (by unfold cost; omega)
  cases h with
  | zero =>
    rw [pow_zero,one_mul] at hu
    exact end_case hu
  | succ h =>
    cases m with
    | zero =>
      rw [pow_zero,one_mul] at hm
      have hz : finrank ℝ V < 1 := by exact_mod_cast hm
      have he : finrank ℝ V = 0 := by omega
      rw [he,Nat.cast_zero,mul_zero] at hu
      exact end_case (by rw [he,Nat.cast_zero]; exact hu)
    | succ m =>
      rw [cost_step]
      refine alice_stage χ V ((1-δ) * (finrank ℝ V:ℝ)) ?_ ?_
      · intro A ha he
        have hm' : (1-δ)^m * finrank ℝ (cut V A) < 1 := by
          refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (pow_nonneg h₁ m)) ?_
          rwa [← mul_assoc,← pow_succ]
        have hu' : (2*δ)^(h+1) * finrank ℝ (cut V A) ≤ u := by
          exact le_trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Submodule.finrank_map_le (mask A) V)) (pow_nonneg h₂ _)) hu
        apply (recurse χ ht hδ hδ' f A T (cut V A) m (h+1)
          (fun y hy => (hp y hy).project ha) hm' hu').mono
        rw [show cost B (Fintype.card I) m (h+1) = cost B (Fintype.card I) (m+1) h by
          unfold cost; ring]
        omega
      intro A ha hh
      refine bob_stage (fun y hy => (hp y hy).restrict ha) ?_
      intro i hi T' ht' he
      have hb := split_bound V A (χ i) δ (hh i hi)
      have hm' : (1-δ)^(m+1) * finrank ℝ (splitSpace V A (χ i)) < 1 := by
        have hh' := hb.trans (show 2 * δ * (finrank ℝ V:ℝ) ≤ finrank ℝ V from
          mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh' (pow_nonneg h₁ _)) hm
      have hu' : (2*δ)^h * finrank ℝ (splitSpace V A (χ i)) ≤ u := by
        refine le_trans (mul_le_mul_of_nonneg_left hb (pow_nonneg h₂ h)) ?_
        rwa [← mul_assoc,← pow_succ]
      exact recurse χ ht hδ hδ' f A T' (splitSpace V A (χ i))
        (m+1) h he hm' hu'
termination_by m + h
decreasing_by all_goals omega

lemma enough {δ : ℝ} {d : ℕ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    (1-δ)^⌈log (2*(d:ℝ)) / δ⌉₊ * d < 1 := by
  let m := ⌈log (2*(d:ℝ)) / δ⌉₊
  have hm : log (2*(d:ℝ)) ≤ m * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have he : 1-δ ≤ exp (-δ) := by linarith only [add_one_le_exp (-δ)]
  calc
    _ ≤ exp (-δ)^m * d := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) he m) (Nat.cast_nonneg _)
    _ ≤ exp (-log (2*(d:ℝ))) * d := by
      rw [← exp_nat_mul]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
    _ < 1 := by
      rw [exp_neg,exp_log (by positivity),inv_mul_lt_iff₀ (by positivity)]
      linarith [show 0 < (d:ℝ) by positivity]

theorem adaptive_reduction : AdaptiveReduction := by
  intro I X Y _ _ _ χ f W d h B δ hd hh hδ hδ' hv hp ht
  have h₁ : 0 ≤ 1-δ := by linarith
  have hW : (finrank ℝ W:ℝ) ≤ d := by exact_mod_cast hv
  have hm := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hW (pow_nonneg h₁ _)) (enough hd hδ hδ')
  have hu := mul_le_mul_of_nonneg_left hW (show 0 ≤ (2*δ)^h by positivity)
  obtain ⟨g,hg,he⟩ := recurse χ ht hδ hδ' f univ univ W _ h
    (fun y _ => hp y) hm hu
  have he' : g = f := funext fun x => funext fun y => he x (mem_univ _) y (mem_univ _)
  rw [he'] at hg
  simpa only [cost,bill,add_assoc] using hg

theorem reduction : Reduction := by
  intro I X Y _ _ _ χ f W d h B δ hd hh hδ hδ' hv hp ht
  exact adaptive_reduction χ f W d h B δ hd hh hδ hδ' hv (hp.adaptive hh) ht

#print axioms adaptive_reduction
#print axioms reduction

end LogRank.MultiplicativeWalk
