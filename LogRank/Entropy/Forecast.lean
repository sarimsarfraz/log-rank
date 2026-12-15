module

public import LogRank.Entropy.Gibbs

/-!
# A predictor from a common sum

Use four independent draws x, y, s, t with laws p, u, w, v. Given z = x+y,
predict a = x+s. Start with the prior on (a,b) where b = y+t. Reweight
by the likelihood ratio of the total a+b given z, then marginalize b.

The log-sum inequality in t gives a scalar telescope. This avoids any
dependence on a formalism for conditional mutual information.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real

variable {A : Type} [Fintype A] [AddCommGroup A] (p u w v : Law A)

theorem conv_interchange : p ⊛ w ⊛ (u ⊛ v) = p ⊛ u ⊛ (w ⊛ v) := by
  rw [conv_assoc,conv_assoc p u,← conv_assoc w u,conv_comm w u,conv_assoc]

/-- Conditional likelihood ratio of a total sum. -/
def ratio (z c : A) : ℝ := (w ⊛ v) (c-z) / (p ⊛ u ⊛ (w ⊛ v)) c

theorem ratio_nn (z c : A) : 0 ≤ ratio p u w v z c :=
  div_nonneg ((w ⊛ v).nn _) ((p ⊛ u ⊛ (w ⊛ v)).nn _)

theorem ratio_pos {x y s t : A}
    (hx : 0 < p x) (hy : 0 < u y) (hs : 0 < w s) (ht : 0 < v t) :
    0 < ratio p u w v (x+y) (x+s+(y+t)) := by
  rw [show x+s+(y+t) = x+y+(s+t) by abel,ratio,add_sub_cancel_left]
  exact div_pos (w.conv_pos v hs ht)
    ((p ⊛ u).conv_pos (w ⊛ v) (p.conv_pos u hx hy) (w.conv_pos v hs ht))

/-- Subprobability forecast of x+s given x+y. -/
def forecast (z a : A) : ℝ := (p ⊛ w) a * (u ⊛ v).E (fun b => ratio p u w v z (a+b))

theorem forecast_nn (z a : A) : 0 ≤ forecast p u w v z a :=
  mul_nonneg ((p ⊛ w).nn _) ((u ⊛ v).E_nonneg fun _ => ratio_nn _ _ _ _ _ _)

theorem forecast_total (z : A) : ∑ a, forecast p u w v z a ≤ 1 := by
  change (p ⊛ w).E (fun a => (u ⊛ v).E (fun b => ratio p u w v z (a+b))) ≤ 1
  rw [← E_conv _ _ (ratio p u w v z),conv_interchange]
  calc
    _ ≤ ∑ c, (w ⊛ v) (c-z) := by
      unfold E ratio
      refine sum_le_sum fun c _ => ?_
      rcases ((p ⊛ u ⊛ (w ⊛ v)).nn c).eq_or_lt with hc|hc
      · rw [← hc,zero_mul]
        exact (w ⊛ v).nn _
      exact (mul_div_cancel₀ _ hc.ne').le
    _ = 1 := by rw [sum_unshift,(w ⊛ v).total]

theorem forecast_pos {x y s : A} (hx : 0 < p x) (hy : 0 < u y) (hs : 0 < w s) :
    0 < forecast p u w v (x+y) (x+s) := by
  obtain ⟨t,ht⟩ := v.exists_pos
  refine mul_pos (p.conv_pos w hx hs) ?_
  unfold E
  exact (mul_pos (u.conv_pos v hy ht) (ratio_pos p u w v hx hy hs ht)).trans_le
    (single_le_sum (f := fun b => (u ⊛ v) b * ratio p u w v (x+y) (x+s+b))
      (fun b _ => mul_nonneg ((u ⊛ v).nn _) (ratio_nn _ _ _ _ _ _)) (mem_univ (y+t)))

/-- Pointwise bound obtained by averaging out the last sample. -/
theorem forecast_one {x y s : A} (hx : 0 < p x) (hy : 0 < u y) (hs : 0 < w s) :
    log (w s) - log (forecast p u w v (x+y) (x+s)) ≤
      v.E (fun t => log (w s) - log ((p ⊛ w) (x+s)) +
        (log (v t) - log ((u ⊛ v) (y+t))) -
        (log ((w ⊛ v) (s+t)) - log ((p ⊛ u ⊛ (w ⊛ v)) (x+y+(s+t))))) := by
  let r := fun b => (u ⊛ v) b * ratio p u w v (x+y) (x+s+b)
  have hr : ∀ t, 0 ≤ r (y+t) := fun t =>
    mul_nonneg ((u ⊛ v).nn _) (ratio_nn _ _ _ _ _ _)
  have hrp : ∀ t, 0 < v t → 0 < r (y+t) := fun t ht =>
    mul_pos (u.conv_pos v hy ht) (ratio_pos p u w v hx hy hs ht)
  have h := v.log_sum (fun t => r (y+t)) hr hrp
  have he : forecast p u w v (x+y) (x+s) = (p ⊛ w) (x+s) * ∑ t, r (y+t) := by
    rw [sum_shift]
    rfl
  have hpos : 0 < ∑ t, r (y+t) := by
    obtain ⟨t,ht⟩ := v.exists_pos
    exact (hrp t ht).trans_le (single_le_sum (f := fun b => r (y+b))
      (fun b _ => hr b) (mem_univ t))
  rw [he,log_mul (p.conv_pos w hx hs).ne' hpos.ne']
  calc
    _ ≤ log (w s) - log ((p ⊛ w) (x+s)) -
        v.E (fun t => log (r (y+t)) - log (v t)) := by linarith
    _ = v.E (fun t => log (w s) - log ((p ⊛ w) (x+s)) -
        (log (r (y+t)) - log (v t))) := by simp only [E_sub,E_const]
    _ = _ := by
      refine v.E_congr fun t ht => ?_
      have htot := (p ⊛ u).conv_pos (w ⊛ v) (p.conv_pos u hx hy) (w.conv_pos v hs ht)
      dsimp [r]
      rw [log_mul (u.conv_pos v hy ht).ne' (ratio_pos p u w v hx hy hs ht).ne',
        ratio,show x+s+(y+t) = x+y+(s+t) by abel,add_sub_cancel_left,
        log_div (w.conv_pos v hs ht).ne' htot.ne']
      ring

/-- Mean relative entropy of the translated noise against a forecast. -/
def risk (q : A → A → ℝ) : ℝ :=
  p.E fun x => u.E fun y => w.E fun s => log (w s) - log (q (x+y) (x+s))

theorem risk_nonneg (q : A → A → ℝ) (h₀ : ∀ z a, 0 ≤ q z a)
    (h₁ : ∀ z, ∑ a, q z a ≤ 1)
    (h₂ : ∀ x y s, 0 < p x → 0 < u y → 0 < w s → 0 < q (x+y) (x+s)) :
    0 ≤ risk p u w q := by
  refine p.le_E_of_forall_le fun x hx => u.le_E_of_forall_le fun y hy => ?_
  refine w.kl_nonneg (fun s => q (x+y) (x+s)) (fun _ => h₀ _ _)
    (fun s hs => h₂ x y s hx hy hs) ?_
  rw [sum_shift]
  exact h₁ _

/-- The rightmost two differences telescope when u and v are random walks. -/
theorem forecast_bound :
    risk p u w (forecast p u w v) ≤ (p ⊛ w).H - w.H +
      ((u ⊛ v).H - v.H) - ((p ⊛ u ⊛ (w ⊛ v)).H - (w ⊛ v).H) := by
  calc
    _ ≤ p.E (fun x => u.E (fun y => w.E (fun s =>
        v.E (fun t => log (w s) - log ((p ⊛ w) (x+s)) +
          (log (v t) - log ((u ⊛ v) (y+t))) -
          (log ((w ⊛ v) (s+t)) - log ((p ⊛ u ⊛ (w ⊛ v)) (x+y+(s+t)))))))) :=
      p.E_mono fun _ hx => u.E_mono fun _ hy => w.E_mono fun _ hs =>
        forecast_one _ _ _ _ hx hy hs
    _ = _ := by
      simp only [E_add,E_sub,E_const,H,E_conv]
      ring

/-- Adding independent noise only decreases an entropy increment. -/
theorem H_conv_increment :
    (p ⊛ (w ⊛ v)).H - (w ⊛ v).H ≤ (p ⊛ w).H - w.H := by
  have h := (risk_nonneg p (atom 0) w _ (forecast_nn p (atom 0) w v)
    (forecast_total p (atom 0) w v)
    (fun _ _ _ => forecast_pos p (atom 0) w v)).trans (forecast_bound p (atom 0) w v)
  simp only [atom_zero_conv,conv_atom_zero] at h
  linarith

end LogRank.Entropy.Law
