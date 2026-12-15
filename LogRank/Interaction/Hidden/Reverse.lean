module
public import LogRank.Interaction.Hidden.Contraction

/-!
# Reverse a finite channel

Bayes reversal and the two formulas for mutual information, including
zero input and output atoms.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] (μ : Law Ω) (F : Ω → Law G)

def info (μ : Law Ω) (F : Ω → Law G) : ℝ :=
  μ.E fun w => (F w).KL (μ.bind F)

lemma info_nonneg : 0 ≤ info μ F :=
  μ.le_E_of_forall_le fun _ h => KL_nonneg (ac_bind μ F h)

def reverse (y : G) : Law Ω :=
  if h : 0 < μ.bind F y then
    { mass := fun w => μ w * F w y / μ.bind F y
      nn := fun w => div_nonneg (mul_nonneg (μ.nn _) ((F w).nn _)) h.le
      total := by
        rw [← sum_div]
        exact div_self h.ne' }
  else μ

lemma reverse_apply {y : G} (h : 0 < μ.bind F y) (w : Ω) :
    reverse μ F y w = μ w * F w y / μ.bind F y := by
  rw [reverse, dite_eq_left h]

lemma reverse_balanced (y : G) (w : Ω) :
    μ.bind F y * reverse μ F y w = μ w * F w y := by
  rcases (μ.bind F).nn y |>.eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact le_antisymm (mul_nonneg (μ.nn _) ((F w).nn _))
      ((single_le_sum (s := univ) (f := fun w => μ w * F w y)
        (fun w _ => mul_nonneg (μ.nn _) ((F w).nn _)) (mem_univ w)).trans_eq h.symm)
  rw [reverse_apply μ F h, mul_div_cancel₀ _ h.ne']

lemma reverse_AC (y : G) : (reverse μ F y).AC μ := by
  by_cases h : 0 < μ.bind F y
  · intro w hw
    have hp := mul_pos h hw
    rw [reverse_balanced] at hp
    exact pos_of_mul_pos_left hp ((F w).nn y)
  rw [reverse, dite_eq_right h]
  exact AC.refl _

lemma E_reverse (f : G → Ω → ℝ) :
    (μ.bind F).E (fun y => (reverse μ F y).E (f y)) =
      μ.E (fun w => (F w).E (fun y => f y w)) := by
  simp only [E, mul_sum, ← mul_assoc, reverse_balanced]
  exact sum_comm

lemma info_reverse :
    (μ.bind F).E (fun y => (reverse μ F y).KL μ) = info μ F := by
  refine (E_reverse μ F (fun y w => log (reverse μ F y w) - log (μ w))).trans ?_
  refine μ.E_congr fun w hw => (F w).E_congr fun y hy => ?_
  have hd := μ.bind_pos F hw hy
  rw [reverse_apply μ F hd, log_div (mul_pos hw hy).ne' hd.ne', log_mul hw.ne' hy.ne']
  ring

variable {B : Type} [Fintype B]

lemma joint_AC {p r : Law Ω} {K : Ω → Law B} {s : Law B}
    (hp : p.AC r) (h : ∀ w, 0 < p w → (K w).AC s) :
    (p.joint K).AC (r.pair s) := by
  rintro ⟨w, y⟩ hy
  have hw := pos_of_mul_pos_left hy ((K w).nn y)
  exact mul_pos (hp w hw) (h w hw y (pos_of_mul_pos_right hy (p.nn _)))

lemma KL_joint {p r : Law Ω} {K : Ω → Law B} {s : Law B}
    (hp : p.AC r) (h : ∀ w, 0 < p w → (K w).AC s) :
    (p.joint K).KL (r.pair s) = p.KL r + p.E fun w => (K w).KL s := by
  rw [KL, E_joint, KL, ← E_add]
  refine p.E_congr fun w hw => ?_
  rw [KL, ← (K w).E_const (log (p w) - log (r w)), ← E_add]
  refine (K w).E_congr fun y hy => ?_
  rw [joint_apply, pair_apply, log_mul hw.ne' hy.ne', log_mul (hp w hw).ne' (h w hw y hy).ne']
  ring

end LogRank.Interaction.Hidden
