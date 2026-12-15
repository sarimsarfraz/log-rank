module

public import LogRank.Entropy.Forecast

/-!
# Entropy gained by a random shift

Adding a uniform bit times a group element increases entropy by log 2
when the translates have disjoint supports. More generally, the deficit
from log 2 is at least half the squared Hellinger affinity.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real

private def gap (a b : ℝ) : ℝ :=
  (a * (log (a+b) - log a) + b * (log (a+b) - log b)) / 2

private theorem gap_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ (a+b) * (a * (log (a+b) - log a)) := by
  rcases ha.eq_or_lt with rfl|ha
  · simp
  have hab := add_pos_of_pos_of_nonneg ha hb
  have h := log_le_sub_one_of_pos (div_pos ha hab)
  rw [log_div ha.ne' hab.ne',le_sub_iff_add_le,le_div_iff₀ hab] at h
  linarith [mul_le_mul_of_nonneg_left h ha.le]

private theorem gap_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a * √b) ^ 2 ≤ (a+b) * gap a b := by
  rw [mul_pow,sq_sqrt ha,sq_sqrt hb,gap]
  have h := gap_term hb ha
  rw [add_comm b a] at h
  linarith [gap_term ha hb]

private theorem gap_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ gap a b := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [gap,ha',hb']
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (gap_sq ha hb)) h

private theorem gap_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap a b = (a+b)/2 * log 2 + (a+b)/2 * log ((a+b)/2) -
      (a * log a + b * log b)/2 := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [gap,ha',hb']
  rw [gap,log_div h.ne' two_ne_zero]
  ring

variable {A : Type} [Fintype A] [AddCommGroup A] (p w : Law A)

/-- Average with the translate by g. -/
def mix (g : A) : Law A where
  mass z := (p z + p (z-g))/2
  nn z := div_nonneg (add_nonneg (p.nn _) (p.nn _)) zero_le_two
  total := by rw [← sum_div,sum_add_distrib,sum_unshift,p.total]; norm_num

theorem mix_apply (g z : A) : p.mix g z = (p z + p (z-g))/2 := rfl

theorem conv_mix (g : A) : p ⊛ w.mix g = (p ⊛ w).mix g := by
  ext z
  simp only [conv_apply,mix_apply,E,mul_div_assoc',mul_add,← sum_div,sum_add_distrib]
  have h : ∀ x : A, z-x-g = z-g-x := fun x => by abel
  simp only [h]

theorem mix_increment (g : A) :
    ((w ⊛ p).mix g).H - (w ⊛ p).H ≤ (w.mix g).H - w.H := by
  have h := H_conv_increment ((atom 0).mix g) w p
  rw [conv_comm _ (w ⊛ p),conv_mix,conv_atom_zero,conv_comm _ w,conv_mix,conv_atom_zero] at h
  exact h

private theorem H_mix_gap (g : A) :
    (p.mix g).H = p.H + log 2 - ∑ z, gap (p z) (p (z-g)) := by
  have h : ∑ z, gap (p z) (p (z-g)) =
      ∑ z, ((p.mix g z) * log 2 + (p.mix g z) * log (p.mix g z) -
        (p z * log (p z) + p (z-g) * log (p (z-g)))/2) :=
    sum_congr rfl fun z _ => gap_eq (p.nn z) (p.nn _)
  rw [h,sum_sub_distrib,sum_add_distrib,← sum_mul,(p.mix g).total,
      ← sum_div,sum_add_distrib,sum_unshift g (fun z => p z * log (p z))]
  unfold H E
  ring

theorem H_mix_of_disjoint (g : A) (h : ∀ z, p z = 0 ∨ p (z-g) = 0) :
    (p.mix g).H = p.H + log 2 := by
  rw [H_mix_gap,sum_eq_zero,sub_zero]
  intro z _
  rcases h z with hz|hz <;> simp [gap,hz]

/-- Hellinger affinity between a law and its translate. -/
def affinity (g : A) : ℝ := ∑ z, √(p z) * √(p (z-g))

theorem affinity_sub (x y : A) :
    p.affinity (y-x) = ∑ z, √(p (z-x)) * √(p (z-y)) := by
  rw [← sum_shift x (fun z => √(p (z-x)) * √(p (z-y)))]
  have h : ∀ z, x+z-y = z-(y-x) := fun z => by abel
  simp only [add_sub_cancel_left,h,affinity]

theorem H_mix_le (g : A) :
    (p.mix g).H ≤ p.H + log 2 - (p.affinity g)^2 / 2 := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun z _ => add_nonneg (p.nn z) (p.nn (z-g)))
    (fun z _ => gap_nonneg (p.nn z) (p.nn (z-g)))
    (fun z _ => gap_sq (p.nn z) (p.nn (z-g)))
  rw [sum_add_distrib,sum_unshift,p.total] at h
  rw [H_mix_gap,affinity]
  linarith

end LogRank.Entropy.Law
