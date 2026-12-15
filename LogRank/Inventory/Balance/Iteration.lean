module

public import LogRank.Inventory.Balance.Measure

/-!
# Balancing by finitely many monotone updates

Add twice the desired marginal bound to each block weight. All
unnormalized edge masses decrease. If the normalizer loses at most
half its mass, the new marginals are at most twice the old ones,
so the new weights satisfy all the desired inequalities. Otherwise
the normalizer halves. A dimension-independent lower bound rules
out 32 d² consecutive halvings.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance

def scale (d : ℕ) : ℝ := 2 ^ (16 * d)

lemma scale_pos (d : ℕ) : 0 < scale d := by unfold scale; positivity

lemma scale_ge (d : ℕ) : 1 ≤ scale d := one_le_pow₀ (by norm_num)

private def limit (d n : ℕ) : ℝ := 2 ^ d + n * (2 * scale d * 2 ^ d)

private lemma limit_bound {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ 32 * d ^ 2) :
    limit d n ≤ 2 ^ (26 * d) := by
  have hd' : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hn' : (n : ℝ) ≤ 32 * (2 ^ d : ℝ) ^ 2 := by
    refine le_trans (by exact_mod_cast hn : (n : ℝ) ≤ 32 * (d : ℝ) ^ 2) ?_
    gcongr
  have h₁ : (2 : ℝ) ^ d ≤ 2 ^ (25 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (n : ℝ) * (2 * scale d * 2 ^ d) ≤ 2 ^ (25 * d) := by
    refine (mul_le_mul_of_nonneg_right hn' (by unfold scale; positivity)).trans ?_
    calc
      _ = (2 : ℝ) ^ (6 + d * 2 + 16 * d + d) := by
        rw [pow_add, pow_add, pow_add, pow_mul, scale]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_two, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

namespace System

variable {V I : Type} [DecidableEq V] {d : ℕ} (X : System I V d) (t : Weights V)

def update : Weights V where
  val x := t x + 2 * scale d * X.marginal (X.aux t) x
  nn x := add_nonneg (t.nn _) (mul_nonneg (mul_nonneg (by norm_num) (scale_pos _).le)
    (X.marginal_nn (fun i _ => X.aux_nn t i) x))

structure Balanced : Prop where
  covers : X.Covers t
  supported : X.Supported t
  mass : ∑ x ∈ X.support, t x ≤ 2 ^ (26 * d)
  stable : ∀ x, scale d * X.marginal (X.aux t) x ≤ t x

lemma le_update (x : Multiset V) : t x ≤ X.update t x :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (scale_pos _).le)
    (X.marginal_nn (fun i _ => X.aux_nn t i) _))

variable {X t}

lemma Supported.update (h : X.Supported t) : X.Supported (X.update t) := by
  intro x hx
  simp only [System.update, h _ hx, X.marginal_zero hx, mul_zero, add_zero]

private lemma update_limit (h : X.Covers t) {n : ℕ} (hb : ∑ x ∈ X.support, t x ≤ limit d n) :
    ∑ x ∈ X.support, X.update t x ≤ limit d (n+1) := by
  have hs := X.marginal_sum (fun i _ => X.aux_nn t i) h.aux_total
  have h₀ := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (scale_pos d).le
  simp only [update, sum_add_distrib, ← mul_sum]
  refine (add_le_add hb (mul_le_mul_of_nonneg_left hs h₀)).trans_eq ?_
  rw [limit, limit, Nat.cast_succ]
  ring

lemma Covers.update_balanced (h : X.Covers t) (hs : X.Supported t)
    (hb : ∑ x ∈ X.support, X.update t x ≤ 2 ^ (26*d))
    (hz : X.Z t ≤ 2 * X.Z (X.update t)) : X.Balanced (X.update t) := by
  have hu := h.mono (X.le_update t)
  refine ⟨hu, hs.update, hb, ?_⟩
  intro x
  have he (i : I) (hi : i ∈ X.S) : X.aux (X.update t) i ≤ 2 * X.aux t i := by
    rw [aux, aux, ← mul_div_assoc, div_le_div_iff₀ hu.Z_pos h.Z_pos]
    refine (mul_le_mul (h.q_mono (X.le_update t) hi) hz h.Z_pos.le (X.q_nn _ _)).trans_eq ?_
    ring
  have hm : X.marginal (X.aux (X.update t)) x ≤ 2 * X.marginal (X.aux t) x := by
    unfold marginal
    rw [mul_sum]
    exact sum_le_sum fun i hi => he i (mem_filter.mp hi).1
  refine (mul_le_mul_of_nonneg_left hm (scale_pos d).le).trans ?_
  rw [← mul_assoc, mul_comm (scale d)]
  exact le_add_of_nonneg_left (t.nn x)

lemma Covers.lower_of_mass (h : X.Covers t) (hd : 1 ≤ d)
    (hb : ∑ x ∈ X.support, t x ≤ 2 ^ (26*d)) :
    1 ≤ X.Z t * 2 ^ (27 * d ^ 2) := by
  have h₁ : (1 : ℝ) + ∑ x ∈ X.support, t x ≤ 2 ^ (27*d) := by
    refine (add_le_add (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 26*d)) hb).trans ?_
    rw [← mul_two, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show 27 * d ^ 2 = (27*d) * d by ring, pow_mul]
  exact h.lower.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (sum_nonneg fun x _ => t.nn x)) h₁ d) h.Z_pos.le)

theorem balance (X : System I V d) (hd : 1 ≤ d) : ∃ t, X.Balanced t := by
  by_contra! hn
  have iter (n : ℕ) (hn' : n ≤ 32 * d ^ 2) :
      ∃ t, X.Covers t ∧ X.Supported t ∧ (∑ x ∈ X.support, t x) ≤ limit d n ∧
        X.Z t * 2 ^ n ≤ 1 := by
    induction n with
    | zero =>
      exact ⟨X.start, X.start_covers, X.start_supported, by simpa [limit] using X.start_bound,
        by simpa using X.start_covers.Z_le⟩
    | succ n ih =>
      obtain ⟨t, h, hs, hb, hz⟩ := ih (by omega)
      have h₁ := update_limit h hb
      have h₂ : 2 * X.Z (X.update t) ≤ X.Z t := le_of_not_ge fun hh =>
        hn _ (h.update_balanced hs (h₁.trans (limit_bound hd hn')) hh)
      refine ⟨_, h.mono (X.le_update t), hs.update, h₁, ?_⟩
      rw [pow_succ', ← mul_assoc, mul_comm (X.Z _)]
      exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans hz
  obtain ⟨t, h, _, hb, hz⟩ := iter _ le_rfl
  have h₁ := h.lower_of_mass hd (hb.trans (limit_bound hd le_rfl))
  have hp : 0 < d ^ 2 := by positivity
  have h₂ : (2 : ℝ) ^ (27 * d ^ 2) < 2 ^ (32 * d ^ 2) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  exact (mul_lt_mul_of_pos_left h₂ h.Z_pos).not_ge (hz.trans h₁)

end System
end LogRank.Balance
