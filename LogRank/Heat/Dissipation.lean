module
public import LogRank.Heat.Basic

/-!
# Word bound and exact entropy dissipation

The likelihood ratio at the next time is compared with the current
likelihood ratio along a single transition. Its mean quotient is one.
The log quotient gives the drop of the divergence under smoothing.
-/

@[expose] public section
noncomputable section

namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G}

def penalty (z : ℝ) : ℝ := z - 1 - log z

theorem penalty_nn {z : ℝ} (hz : 0 < z) : 0 ≤ penalty z :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hz)

theorem abs_log_le {z : ℝ} (hz : 0 < z) : |log z| ≤ 2 * √(penalty z) + penalty z := by
  have hl := log_le_sub_one_of_pos (sqrt_pos_of_pos hz)
  rw [log_sqrt hz.le] at hl
  have hu : (√z - 1)^2 ≤ penalty z := by
    unfold penalty
    nlinarith [sq_sqrt hz.le]
  have hu' := le_sqrt_of_sq_le hu
  have hl' := le_sqrt_of_sq_le (show (1 - √z)^2 ≤ penalty z by nlinarith)
  apply abs_le.mpr
  constructor
  · have he : 1-z ≤ 2*(1-√z) := by nlinarith [sq_sqrt hz.le,sq_nonneg (1-√z)]
    linarith [show penalty z = z - 1 - log z from rfl]
  · linarith [penalty_nn hz]

namespace Kernel
variable (W : Kernel η)

def diff (t : ℕ) (h q : G) : ℝ := log (W.p t q) - log (W.p t (q+h))

theorem D_eq (t : ℕ) (h : G) : W.D t h = (W.p t).E (W.diff t h) := rfl

theorem log_shift {x : G} (hx : 0 < η x) (q : G) :
    log (W.step q) - log (W.step (q+x)) ≤ log (2 / η x) := by
  rw [← log_div (W.pos _).ne' (W.pos _).ne']
  apply log_le_log (div_pos (W.pos _) (W.pos _))
  rw [div_le_div_iff₀ (W.pos _) hx,mul_comm (W.step q),add_comm q x]
  exact (η.mul_le_conv W.step x q).trans (W.control _)

theorem log_word {I : Type} (S : Finset I) (a : I → G) (ha : ∀ i ∈ S, 0 < η (a i))
    (q : G) : log (W.step q) - log (W.step (q + ∑ i ∈ S, a i)) ≤
      ∑ i ∈ S, log (2 / η (a i)) := by
  induction S using Finset.induction_on generalizing q with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,← add_assoc]
    have h := ih (fun j hj => ha j (mem_insert_of_mem hj)) (q+a i)
    linarith [W.log_shift (ha i (mem_insert_self _ _)) q]

/-- Finite version of (3), with no dependence of the individual costs
on the length of the word. -/
theorem word {I : Type} (S : Finset I) (a : I → G) (ha : ∀ i ∈ S, 0 < η (a i)) :
    W.D 1 (∑ i ∈ S, a i) ≤ ∑ i ∈ S, log (2 / η (a i)) := by
  rw [D,p_one]
  exact W.step.E_le_of_forall_le fun q _ => W.log_word S a ha q

/-- Likelihood ratio after an extra step divided by the old likelihood ratio. -/
def ratio (t : ℕ) (h q x : G) : ℝ :=
  W.p (t+1) (q+x) / W.p (t+1) (q+x+h) * W.p t (q+h) / W.p t q

theorem ratio_pos {t : ℕ} (ht : 1 ≤ t) (h q x : G) : 0 < W.ratio t h q x :=
  div_pos (mul_pos (div_pos (W.p_pos (by omega) _) (W.p_pos (by omega) _))
    (W.p_pos ht _)) (W.p_pos ht _)

theorem log_ratio_eq {t : ℕ} (ht : 1 ≤ t) (h q x : G) :
    log (W.ratio t h q x) = W.diff (t+1) h (q+x) - W.diff t h q := by
  have hp := W.p_pos (t := t+1) (by omega)
  rw [ratio,log_div (mul_pos (div_pos (hp _) (hp _)) (W.p_pos ht _)).ne' (W.p_pos ht q).ne',
    log_mul (div_pos (hp _) (hp _)).ne' (W.p_pos ht _).ne',
    log_div (hp _).ne' (hp _).ne',diff,diff]
  ring

theorem E_ratio {t : ℕ} (ht : 1 ≤ t) (h : G) :
    (W.p t).E (fun q => W.step.E (W.ratio t h q)) = 1 := by
  let f (y : G) := W.p (t+1) (y-h) / W.p (t+1) y
  have he (x : G) : (W.p t).E (fun q => W.ratio t h q x) =
      (W.p t).E (fun q => f (q+x)) := by
    rw [E,E,← sum_shift h (fun q => W.p t q * f (q+x))]
    refine sum_congr rfl fun q _ => ?_
    dsimp only [ratio,f]
    rw [show h+q+x = q+x+h by abel,add_sub_cancel_right,add_comm h q,
      mul_div_cancel₀ _ (W.p_pos ht _).ne',mul_comm]
  rw [E_comm]
  simp_rw [he]
  rw [E_comm,← E_conv,conv_comm,← W.p_succ]
  calc
    _ = ∑ y, W.p (t+1) (y-h) :=
      sum_congr rfl fun y _ => mul_div_cancel₀ _ (W.p_pos (by omega) _).ne'
    _ = 1 := by rw [sum_unshift,(W.p (t+1)).total]

theorem E_log_ratio {t : ℕ} (ht : 1 ≤ t) (h : G) :
    (W.p t).E (fun q => W.step.E (fun x => log (W.ratio t h q x))) =
      W.D (t+1) h - W.D t h := by
  simp_rw [W.log_ratio_eq ht,E_sub,E_const]
  rw [← E_conv _ _ (W.diff (t+1) h),conv_comm,← W.p_succ]
  rfl

/-- Discrete dissipation identity corresponding to (4). -/
theorem dissipation {t : ℕ} (ht : 1 ≤ t) (h : G) :
    (W.p t).E (fun q => W.step.E (fun x => penalty (W.ratio t h q x))) =
      W.D t h - W.D (t+1) h := by
  simp only [penalty,E_sub,E_const]
  rw [W.E_ratio ht,W.E_log_ratio ht]
  ring

theorem drop_nn {t : ℕ} (ht : 1 ≤ t) (h : G) : 0 ≤ W.D t h - W.D (t+1) h := by
  rw [← W.dissipation ht]
  exact (W.p t).E_nonneg fun q => W.step.E_nonneg fun x => penalty_nn (W.ratio_pos ht h q x)

theorem D_anti {t u : ℕ} (ht : 1 ≤ t) (htu : t ≤ u) (h : G) : W.D u h ≤ W.D t h := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u hut ih => exact (sub_nonneg.mp (W.drop_nn (ht.trans hut) h)).trans ih

end Kernel
end LogRank.Heat
