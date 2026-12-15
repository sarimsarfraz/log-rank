module
public import LogRank.DyadicNoise.Motion

/-! Likelihood ratio identities for the numerator and denominator of a translated divergence. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {w : Law G}

lemma ratio_pos (hw : ∀ x, 0 < w x) (a b z : G) : 0 < ratio w a b z :=
  div_pos (mul_pos (hw _) (hw _)) (mul_pos (hw _) (hw _))

lemma log_ratio (hw : ∀ x, 0 < w x) (a b z : G) :
    log (ratio w a b z) =
      log (w (z+a)) + log (w (z+b)) - log (w z) - log (w (z+a+b)) := by
  rw [ratio, log_div (mul_pos (hw _) (hw _)).ne' (mul_pos (hw _) (hw _)).ne',
    log_mul (hw _).ne' (hw _).ne', log_mul (hw _).ne' (hw _).ne']
  ring

lemma E_log_ratio (hw : ∀ x, 0 < w x) (a b : G) :
    w.E (fun z => log (ratio w a b z)) = D w (a+b) - D w a - D w b := by
  simp only [log_ratio hw, D_eq, E_sub, E_add, add_assoc]
  ring

lemma numerator (hw : ∀ x, 0 < w x) (a b : G) :
    ∑ z, velocity w b z * (log (w z) - log (w (z+a))) =
      w.E (fun z => log (ratio w a b z)) := by
  rw [velocity_test]
  refine w.E_congr fun z _ => ?_
  rw [log_ratio hw, add_right_comm z b a]
  ring

lemma denominator (hw : ∀ x, 0 < w x) (a b : G) :
    ∑ z, w z * (velocity w b (z+a) / w (z+a)) = w.E (ratio w a b) - 1 := by
  rw [← sum_shift b (fun z => w z * (velocity w b (z+a) / w (z+a)))]
  calc
    _ = ∑ z, (w z * ratio w a b z - w (b+z)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [velocity, shift_apply, show b + z + a - b = z + a by abel,
        show b + z + a = z+a+b by abel, add_comm b z, ratio]
      have ha := hw (z+a+b)
      have hz := hw z
      field_simp
    _ = _ := by rw [sum_sub_distrib, sum_shift, w.total, E]

lemma decay_eq (hw : ∀ x, 0 < w x) (a b : G) :
    decay w a b = w.E (ratio w a b) - 1 - w.E (fun z => log (ratio w a b z)) := by
  simp only [decay, phi, exp_log (ratio_pos hw _ _ _), E_sub, E_const]

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by unfold phi; linarith [add_one_le_exp x]

lemma decay_nonneg (w : Law G) (a b : G) : 0 ≤ decay w a b :=
  w.E_nonneg fun _ => phi_nonneg _

end LogRank.Dyadic
