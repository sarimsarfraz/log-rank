module

public import LogRank.Entropy.Law

/-!
# Entropy and finite log-sum inequalities

Use natural logarithms. In each estimate the comparison weight has to
be positive only where the original distribution charges mass.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] (p : Law A)

/-- Shannon entropy, with the summand at zero equal to zero. -/
def H : ℝ := -p.E (fun x => log (p x))

theorem E_log : p.E (fun x => log (p x)) = -p.H := by simp [H]

theorem H_nonneg : 0 ≤ p.H := by
  unfold H
  exact neg_nonneg.mpr (p.E_le_of_forall_le fun x hx => log_nonpos hx.le (p.le_one x))

@[simp] theorem H_atom (x : A) : (atom x).H = 0 := by
  rw [H,atom_E]
  simp [atom]

theorem log_ratio (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a → 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa
  have hh := log_le_sub_one_of_pos (div_pos (h ha) ha)
  rw [log_div (h ha).ne' ha.ne'] at hh
  refine (mul_le_mul_of_nonneg_left hh ha.le).trans_eq ?_
  field_simp

theorem gibbs (b : A → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hp : ∀ x, 0 < p x → 0 < b x) :
    p.E (fun x => log (b x) - log (p x)) ≤ (∑ x, b x) - 1 := by
  calc
    _ ≤ ∑ x, (b x - p x) :=
      sum_le_sum fun x _ => log_ratio _ _ (p.nn x) (hb x) (hp x)
    _ = _ := by rw [sum_sub_distrib,p.total]

theorem kl_nonneg (b : A → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hp : ∀ x, 0 < p x → 0 < b x) (hs : ∑ x, b x ≤ 1) :
    0 ≤ p.E (fun x => log (p x) - log (b x)) := by
  have h := p.gibbs b hb hp
  rw [E_sub] at h ⊢
  linarith

theorem log_sum (b : A → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hp : ∀ x, 0 < p x → 0 < b x) :
    p.E (fun x => log (b x) - log (p x)) ≤ log (∑ x, b x) := by
  let T := ∑ x, b x
  have hT : 0 < T := by
    obtain ⟨x,hx⟩ := p.exists_pos
    exact (hp x hx).trans_le (single_le_sum (f := b) (fun y _ => hb y) (mem_univ x))
  have h := p.gibbs (fun x => b x / T) (fun x => div_nonneg (hb x) hT.le)
    (fun x hx => div_pos (hp x hx) hT)
  rw [← sum_div, show (∑ x, b x) / T = 1 from div_self hT.ne',sub_self] at h
  have e := p.E_congr (f := fun x => log (b x / T) - log (p x))
    (g := fun x => (log (b x) - log (p x)) - log T) (fun x hx => by
      rw [log_div (hp x hx).ne' hT.ne']
      ring)
  rw [e,E_sub,E_const] at h
  exact sub_nonpos.mp h

theorem H_le_log_card (S : Finset A) (hs : ∀ x, 0 < p x → x ∈ S) :
    p.H ≤ log (S.card : ℝ) := by
  have h := p.log_sum (fun x => if x ∈ S then 1 else 0)
    (fun x => by split <;> simp) (fun x hx => by simp [hs x hx])
  have e := p.E_congr (f := fun x => log (if x ∈ S then (1:ℝ) else 0))
    (g := fun _ => 0) (fun x hx => by simp [hs x hx])
  rw [E_sub,e,E_const,zero_sub] at h
  simpa [H] using h

variable [AddCommGroup A] (w : Law A)

theorem H_conv_ge : w.H ≤ (p ⊛ w).H := by
  have h : 0 ≤ p.E (fun x => w.E (fun y => log (w y) - log ((p ⊛ w) (x+y)))) := by
    refine p.le_E_of_forall_le fun x hx => ?_
    apply w.kl_nonneg (fun y => (p ⊛ w) (x+y)) (fun _ => (p ⊛ w).nn _)
      (fun y hy => p.conv_pos w hx hy)
    rw [sum_shift,(p ⊛ w).total]
  simp only [E_sub,E_const] at h
  rw [← E_conv p w (fun z => log ((p ⊛ w) z))] at h
  simpa only [H,neg_le_neg_iff] using sub_nonneg.mp h

theorem H_conv_le : (p ⊛ w).H ≤ p.H + w.H := by
  have h : p.E (fun x => w.E (fun y => log (p x) + log (w y))) ≤
      p.E (fun x => w.E (fun y => log ((p ⊛ w) (x+y)))) := by
    refine p.E_mono fun x hx => w.E_mono fun y hy => ?_
    rw [← log_mul hx.ne' hy.ne']
    exact log_le_log (mul_pos hx hy) (p.mul_le_conv w x y)
  simp only [E_add,E_const] at h
  rw [← E_conv p w (fun z => log ((p ⊛ w) z))] at h
  unfold H
  linarith

theorem H_walk_le (n : ℕ) : (p.walk n).H ≤ n * p.H := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_succ,Nat.cast_succ]
    exact (p.H_conv_le (p.walk n)).trans (by linarith)

end LogRank.Entropy.Law
