module
public import LogRank.Heat.Dissipation

/-!
# Additivity error at one time

The quotient in the dissipation identity compares two consecutive times.
To return to the original time we use the zero transition from the new
location. The two changes of law cost at most eight each.
-/

@[expose] public section
noncomputable section

namespace LogRank.Heat.Kernel
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η)

/-- Absolute error in additivity for two increments. -/
def defect (t : ℕ) (h x : G) : ℝ := |W.D t x + W.D t h - W.D t (h+x)|

private theorem E_log_abs {t : ℕ} (ht : 1 ≤ t) (h : G) :
    (W.p t).E (fun q => W.step.E (fun x => |log (W.ratio t h q x)|)) ≤
      2 * √(W.D t h - W.D (t+1) h) + (W.D t h - W.D (t+1) h) := by
  let r (z : G × G) := W.ratio t h z.1 z.2
  let P := (W.p t).joint (fun _ => W.step)
  have hd : P.E (fun z => penalty (r z)) = W.D t h - W.D (t+1) h := by
    rw [E_joint]
    exact W.dissipation ht h
  have hr (z) : 0 < r z := W.ratio_pos ht h _ _
  have hl := P.E_mono (f := fun z => |log (r z)|)
    (g := fun z => 2 * √(penalty (r z)) + penalty (r z))
    (fun z _ => abs_log_le (hr z))
  rw [E_add,E_mul_left,hd,E_joint] at hl
  have hs := P.E_sqrt_le (f := fun z => penalty (r z)) fun z => penalty_nn (hr z)
  rw [hd] at hs
  exact hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left hs zero_le_two) _)

private theorem log_split {t : ℕ} (ht : 1 ≤ t) (h x : G) :
    W.defect t h x ≤ (W.p t).E (fun q => |log (W.ratio t h q x)| +
        |log (W.ratio t h (q+x) 0)|) := by
  have he : W.D t x + W.D t h - W.D t (h+x) = (W.p t).E
      (fun q => log (W.ratio t h (q+x) 0) - log (W.ratio t h q x)) := by
    rw [D_eq,D_eq,D_eq,← E_add,← E_sub]
    refine (W.p t).E_congr fun q _ => ?_
    rw [W.log_ratio_eq ht,W.log_ratio_eq ht,add_zero]
    unfold diff
    rw [show q+(h+x) = q+x+h by abel]
    ring
  rw [defect,he]
  refine ((W.p t).abs_E_le _).trans ((W.p t).E_mono fun q _ => ?_)
  rw [abs_sub_comm]
  exact abs_sub _ _

private theorem hold_control {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) : f 0 ≤ 4 * W.step.E f := by
  have he : W.step 0 * f 0 ≤ W.step.E f :=
    single_le_sum (f := fun x => W.step x * f x)
      (fun x _ => mul_nonneg (W.step.nn _) (hf _)) (mem_univ _)
  linarith [mul_le_mul_of_nonneg_right W.stay (hf 0)]

private theorem zero_cost {t : ℕ} (ht : 1 ≤ t) (h : G) :
    η.E (fun x => (W.p t).E (fun q => |log (W.ratio t h (q+x) 0)|)) ≤
      8 * (W.p t).E (fun q => W.step.E (fun x => |log (W.ratio t h q x)|)) := by
  let f (q : G) := |log (W.ratio t h q 0)|
  rw [E_comm,← E_conv _ _ f,conv_comm]
  have hl := (η ⊛ W.p t).E_dom (W.p t) (W.p_control ht) (f := f) (fun q => abs_nonneg _)
  have hr : (W.p t).E f ≤
      4 * (W.p t).E (fun q => W.step.E (fun x => |log (W.ratio t h q x)|)) := by
    rw [← E_mul_left]
    refine (W.p t).E_mono fun q _ => ?_
    exact W.hold_control (f := fun x => |log (W.ratio t h q x)|) fun _ => abs_nonneg _
  exact hl.trans ((mul_le_mul_of_nonneg_left hr zero_le_two).trans_eq (by ring))

/-- Pointwise-in-time estimate for (5). -/
theorem defect_bound {t : ℕ} (ht : 1 ≤ t) (h : G) :
    η.E (W.defect t h) ≤
      16 * (2 * √(W.D t h - W.D (t+1) h) + (W.D t h - W.D (t+1) h)) := by
  let f (q x : G) := |log (W.ratio t h q x)|
  have hl : η.E (fun x => (W.p t).E (fun q => f q x)) ≤
      8 * (W.p t).E (fun q => W.step.E (f q)) := by
    rw [E_comm,← E_mul_left]
    exact (W.p t).E_mono fun q _ => η.E_dom W.step W.dom (fun _ => abs_nonneg _)
  have hd := η.E_mono (f := W.defect t h) (g := fun x => (W.p t).E
    (fun q => |log (W.ratio t h q x)| + |log (W.ratio t h (q+x) 0)|))
    (fun x _ => W.log_split ht h x)
  simp only [E_add] at hd
  dsimp only [f] at hl
  linarith [W.zero_cost ht h,W.E_log_abs ht h]

end LogRank.Heat.Kernel
