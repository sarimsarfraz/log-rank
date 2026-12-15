module
public import LogRank.MonoidHeat.Likelihood

/-!
# A joint test for comparing two noisy sums

The second sample is fresh walk noise. For each fixed value of this
sample, the last factor averages to one under the target-letter law.
A small positive floor allows testing the same log likelihood under a
different input law.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M] (η ν : Law M)

def Fits (ν : Law M) (B : ℝ) (a : M) : Prop := exp (-(B-1)) ≤ ν a

def score (s : ℕ) (B : ℝ) (a z : M) : ℝ :=
  if Fits ν B a then log (floored (channel η s a) (base η ν s) (exp (-B)) z) else 0

def target (t : ℕ) (u : M) : M → ℝ :=
  floored (channel η t u) (base η ν t) 1

def forecast (s t : ℕ) (u z : M) : ℝ :=
  (p η s).E fun b => target η ν (s+t) u (z+b)

def ratio (s t : ℕ) (u a w q : M) : ℝ :=
  target η ν (s+t) u (q+w) / forecast η ν s t u (a+w)

def jointTest (s t : ℕ) (B : ℝ) (a u : M) (x : M × M) : ℝ :=
  floored (channel η s a) (base η ν s) (exp (-B)) x.1 * ratio η ν s t u a x.2 x.1

variable {ν} {B : ℝ} {a u : M}

omit [AddCommMonoid M] in
lemma Fits.pos (h : Fits ν B a) : 0 < ν a := (exp_pos _).trans_le h

lemma score_bound (ν : Law M) (s : ℕ) (hb : 1 ≤ B) (a q : M) :
    |score η ν s B a q| ≤ B := by
  unfold score
  split_ifs with h
  · rw [abs_le]
    have hd := exp_pos (-B)
    refine ⟨(log_exp (-B)).symm.le.trans (log_le_log hd (floor_le _ _ _ _)), ?_⟩
    have he : exp (-B) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact (log_le_log (floored_pos _ _ hd _) (floored_le hb he (channel_bound η h s) q)).trans_eq
      (log_exp _)
  rw [abs_zero]
  linarith

lemma score_lower (s : ℕ) (ha : Fits ν B a) :
    D η ν a s ≤ (channel η s a).E (score η ν s B a) := by
  unfold score
  simp only [ite_eq_left ha]
  exact KL_le_log_floored (channel_ac η ha.pos s) (exp_pos _).le

lemma one_le_target (ν : Law M) (t : ℕ) (u z : M) : 1 ≤ target η ν t u z :=
  floor_le _ _ _ _

lemma one_le_forecast (ν : Law M) (s t : ℕ) (u z : M) :
    1 ≤ forecast η ν s t u z :=
  (p η s).le_E_of_forall_le fun _ _ => one_le_target _ _ _ _ _

lemma forecast_E (s t : ℕ) (hu : 0 < ν u) :
    (base η ν t).E (forecast η ν s t u) ≤ 2 := by
  unfold forecast
  rw [E_base_add, Nat.add_comm t s, target, E_floored (channel_ac η hu _)]
  norm_num

lemma ratio_E (ν : Law M) (s t : ℕ) (u a w : M) :
    (channel η s a).E (ratio η ν s t u a w) = 1 := by
  rw [E_channel]
  have he (b : M) : ratio η ν s t u a w (a+b) =
      target η ν (s+t) u (a+w+b) * (forecast η ν s t u (a+w))⁻¹ := by
    rw [ratio, add_right_comm a b w,div_eq_mul_inv]
  simp_rw [he]
  rw [Law.E_mul_right]
  exact mul_inv_cancel₀ (zero_lt_one.trans_le (one_le_forecast _ _ _ _ _ _)).ne'

lemma ratio_bound (s t : ℕ) (a w q : M) (hb : 1 ≤ B) (hu : Fits ν B u) :
    ratio η ν s t u a w q ≤ exp B := by
  have hf := one_le_forecast η ν s t u (a+w)
  apply (div_le_iff₀ (zero_lt_one.trans_le hf)).mpr
  exact (floored_le hb le_rfl (channel_bound η hu (s+t)) _).trans
    (le_mul_of_one_le_right (exp_pos _).le hf)

lemma jointTest_pos (ν : Law M) (s t : ℕ) (B : ℝ) (a u : M) (x : M × M) :
    0 < jointTest η ν s t B a u x :=
  mul_pos (floored_pos _ _ (exp_pos _) _) (div_pos
    (zero_lt_one.trans_le (one_le_target _ _ _ _ _))
    (zero_lt_one.trans_le (one_le_forecast _ _ _ _ _ _)))

lemma jointTest_E (s t : ℕ) (hb : 1 ≤ B) (ha : Fits ν B a) (hu : Fits ν B u) :
    ((base η ν s).pair (p η t)).E (jointTest η ν s t B a u) ≤ 2 := by
  rw [Law.E_pair,Law.E_comm]
  refine (p η t).E_le_of_forall_le fun w _ => ?_
  unfold jointTest
  rw [E_floored_mul (channel_ac η ha.pos s),ratio_E]
  have hh := (base η ν s).E_le_of_forall_le (f := ratio η ν s t u a w)
    (fun q _ => ratio_bound η s t a w q hb hu)
  have he := mul_le_mul_of_nonneg_left hh (exp_pos (-B)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at he
  linarith only [he]

end LogRank.MonoidHeat
