module
public import LogRank.MonoidHeat.Test

/-!
# A variational comparison without subtraction

Evaluate a joint likelihood test on a noisy aggregate and fresh noise.
Its log separates into a bounded score, a reward for observing the
aggregate at the longer time, and a forecast cost. On averaging over
each observed fiber, the forecast is shared and is paid from the
posterior divergence. The remaining information is bounded by two
decreases of divergence along the walk.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Real
open Heat (posterior info posterior_pos_iff)
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]
  (η : Law M) {ν : Law M} {B : ℝ} {a u : M}

lemma log_jointTest (s t : ℕ) (ha : Fits ν B a) (u q w : M) :
    log (jointTest η ν s t B a u (q,w)) =
      score η ν s B a q + log (target η ν (s+t) u (q+w)) -
        log (forecast η ν s t u (a+w)) := by
  have ht := zero_lt_one.trans_le (one_le_target η ν (s+t) u (q+w))
  have hf := zero_lt_one.trans_le (one_le_forecast η ν s t u (a+w))
  simp only [score,ite_eq_left ha,jointTest,ratio]
  rw [log_mul (floored_pos _ _ (exp_pos _) _).ne' (div_pos ht hf).ne',
    log_div ht.ne' hf.ne']
  ring

lemma log_jointTest_E (s t : ℕ) (ha : Fits ν B a) (u : M) :
    ((channel η s u).pair (p η t)).E (fun x => log (jointTest η ν s t B a u x)) =
      (channel η s u).E (score η ν s B a) +
        (channel η (s+t) u).E (fun z => log (target η ν (s+t) u z)) -
        (channel η t a).E (fun z => log (forecast η ν s t u z)) := by
  rw [Law.E_pair]
  simp only [log_jointTest η s t ha, Law.E_add, Law.E_sub, Law.E_const]
  rw [E_channel_add η s t u (fun z => log (target η ν (s+t) u z)), E_channel η t a]

lemma bridge_point (s t : ℕ) (hb : 1 ≤ B) (ha : Fits ν B a) (hu : Fits ν B u) :
    (channel η s u).E (score η ν s B a) + D η ν u (s+t) ≤
      D η ν u s + 1 + (channel η t a).E (fun z => log (forecast η ν s t u z)) := by
  have hac := channel_ac η hu.pos s
  have ht : ((channel η s u).pair (p η t)).AC ((base η ν s).pair (p η t)) := by
    intro x hx
    have hx' := pos_of_mul_pos_left hx ((p η t).nn x.2)
    exact mul_pos (hac _ hx') (pos_of_mul_pos_right hx hx'.le)
  have h := KL_test ht _ (jointTest_pos η ν s t B a u) (jointTest_E η s t hb ha hu)
  have hz : (p η t).KL (p η t) = 0 := by simp [Law.KL]
  rw [log_jointTest_E η s t ha, Law.KL_pair _ _ hac (Law.AC.refl _),hz,add_zero] at h
  have h' : D η ν u (s+t) ≤ (channel η (s+t) u).E (fun z => log (target η ν (s+t) u z)) :=
    KL_le_log_floored (channel_ac η hu.pos _) zero_le_one
  change _ ≤ D η ν u s + 1 at h
  linarith only [h,h']


variable {Ω V : Type} [Fintype Ω] (ρ : Law Ω) (F : Ω → V) (A U : Ω → M)

lemma forecast_info (s t : ℕ) (ha : ∀ x, 0 < ρ x → 0 < ν (A x))
    (hu : ∀ x, 0 < ρ x → 0 < ν (U x))
    (hf : ∀ x y, 0 < ρ x → 0 < ρ y → F x = F y → U x = U y) :
    ρ.E (fun x => (channel η t (A x)).E (fun z => log (forecast η ν s t (U x) z))) +
      info ρ F (fun x => channel η t (A x)) ≤ ρ.E (fun x => D η ν (A x) t) + 1 := by
  let C (x : Ω) := channel η t (A x)
  let Q (x : Ω) := (posterior ρ F x).bind C
  have hq (x : Ω) (hx : 0 < ρ x) : (Q x).AC (base η ν t) := by
    intro y hy
    obtain ⟨w,hw,hw'⟩ := ((posterior ρ F x).bind_pos_iff C y).mp hy
    exact channel_ac η (ha w ((posterior_pos_iff ρ F hx _).mp hw).1) t y hw'
  have he :
      ρ.E (fun x => (Q x).E (fun z => log (forecast η ν s t (U x) z))) =
      ρ.E (fun x => (channel η t (A x)).E (fun z => log (forecast η ν s t (U x) z))) := by
    simp only [Q,Law.E_bind]
    exact Heat.E_fiber ρ F
      (fun x y => (C y).E (fun z => log (forecast η ν s t (U x) z)))
      (fun x y hx hy h => by rw [hf x y hx hy h])
  have hh := ρ.E_mono fun x hx => KL_test (hq x hx) (forecast η ν s t (U x))
    (fun z => zero_lt_one.trans_le (one_le_forecast η ν s t (U x) z))
    (forecast_E η s t (hu x hx))
  rw [he,Law.E_add,Law.E_const] at hh
  unfold D
  rw [Heat.info_chain ρ F C (base η ν t)]
  change _ + info ρ F C ≤ info ρ F C + ρ.E (fun x => (Q x).KL (base η ν t)) + 1
  linarith only [hh]

/-- A comparison of bounded scores suffices even when some atoms
have zero probability under one of the two laws. -/
theorem info_bridge (s t : ℕ) (hb : 1 ≤ B)
    (ha : ∀ x, 0 < ρ x → Fits ν B (A x)) (hu : ∀ x, 0 < ρ x → Fits ν B (U x))
    (hf : ∀ x y, 0 < ρ x → 0 < ρ y → F x = F y → U x = U y)
    (he : ρ.E (fun x => (channel η s (A x)).E (score η ν s B (A x))) ≤
      ρ.E (fun x => (channel η s (U x)).E (score η ν s B (A x))) + 1) :
    info ρ F (fun x => channel η t (A x)) ≤
      ρ.E (fun x => D η ν (A x) t - D η ν (A x) s) +
      ρ.E (fun x => D η ν (U x) s - D η ν (U x) (s+t)) + 3 := by
  have h₁ := ρ.E_mono fun x hx => bridge_point η s t hb (ha x hx) (hu x hx)
  rw [Law.E_add, Law.E_add, Law.E_add, Law.E_const] at h₁
  have h₂ := ρ.E_mono fun x hx => score_lower η s (ha x hx)
  have h₃ := forecast_info η ρ F A U s t (fun x hx => (ha x hx).pos)
    (fun x hx => (hu x hx).pos) hf
  rw [Law.E_sub, Law.E_sub]
  linarith only [h₁,h₂,h₃,he]

end LogRank.MonoidHeat
