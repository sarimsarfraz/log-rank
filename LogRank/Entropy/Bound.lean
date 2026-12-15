module

public import LogRank.Entropy.Walk
public import LogRank.Entropy.Separate

/-!
# A uniform entropy bound for one summand

Take K = X⁸ and q = 8d, so that the support size is at most X^q.
The noise length is at most X and the affinity cutoff is 1/X. An
explicit threshold on X suffices independently of the sum length.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

private theorem bad_cost {M L C X W : ℝ} {q : ℕ}
    (hX : 1 + 2 * C * (q : ℝ)^2 ≤ X) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hL' : L ≤ q * X) (hW : W ≤ X * (q * X))
    (hM : M * (X^8 * (X⁻¹)^2) ≤ 2 * C * W) : M * L ≤ 1 := by
  have hx : 1 ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) hX
  have hx' : 0 < X := by linarith
  have he : X^8 * (X⁻¹)^2 = X^6 := by field_simp
  rw [he] at hM
  apply le_of_mul_le_mul_right _ (show 0 < X^6 by positivity)
  calc
    _ = M * X^6 * L := by ring
    _ ≤ 2 * C * (X * (q * X)) * ((q : ℝ) * X) := by
      exact mul_le_mul (hM.trans (mul_le_mul_of_nonneg_left hW (by positivity)))
        hL' hL (by positivity)
    _ = 2 * C * (q : ℝ)^2 * X^3 := by ring
    _ ≤ X * X^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = X^4 := by ring
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ hx (by norm_num)

theorem half_le_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  exact h

theorem log_two_le_log_double {n : ℕ} (hn : 1 ≤ n) : log 2 ≤ log (2 * (n:ℝ)) := by
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact log_le_log (by norm_num) (by linarith)

theorem log_double_pos {n : ℕ} (hn : 1 ≤ n) : 0 < log (2 * (n:ℝ)) :=
  (log_pos (by norm_num : (1:ℝ) < 2)).trans_le (log_two_le_log_double hn)

/-- Coefficient of log(2n) in the information bound. -/
def budget (q : ℕ) : ℕ := 4*q^2 + 4*q + 16

theorem budget_pos (q : ℕ) : 0 < budget q := by unfold budget; omega

private theorem budget_bound {n q : ℕ} (hn : 1 ≤ n) :
    2 * (q : ℝ) * (q * log (4 * (n:ℝ))) + 2 * (q + 4 : ℝ) ≤
      budget q * log (2 * (n:ℝ)) := by
  have hlog := log_two_le_log_double hn
  have hl : log (4 * (n:ℝ)) ≤ 2 * log (2 * (n:ℝ)) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [show 4 * (n:ℝ) = 2 * (2 * (n:ℝ)) by ring,log_mul two_ne_zero (by positivity)]
    linarith
  have hh := half_le_log_two.trans hlog
  unfold budget
  push_cast
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (q:ℝ)),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) q)]

variable {A : Type} [Fintype A] [AddCommGroup A] (p : Law A)

/-- Entropy bound at every positive sum length beyond a common threshold. -/
theorem loss_bound {X C : ℝ} {q : ℕ} (hX : 1+2*C*(q:ℝ)^2 ≤ X)
    (hC : 0 ≤ C) (hq : 1 ≤ q) {μ : A → ℝ} {S : Finset A}
    (hs : ∀ x, 0 < p x → x ∈ S) (hcard : (S.card : ℝ) ≤ X^q)
    (hdom : ∀ x, p x ≤ C * μ x) (hnf : NoFold μ S (X^8))
    (n : ℕ) (hn : 1 ≤ n) :
    p.loss n ≤ budget q * log (2 * (n:ℝ)) := by
  have hx : 1 ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) hX
  have hx' : 0 < X := by linarith
  have hδ := (inv_pos.mpr hx').le
  have hr : 0 < (S.card : ℝ) := by
    obtain ⟨x,hx⟩ := p.exists_pos
    exact_mod_cast card_pos.mpr ⟨x,hs x hx⟩
  have hlog : log (S.card:ℝ) ≤ q * log X := by
    rw [← log_pow]
    exact log_le_log hr hcard
  have hL := hlog.trans (mul_le_mul_of_nonneg_left (log_le_self hx'.le)
    (Nat.cast_nonneg (α:=ℝ) q))
  have hp := p.H_le_log_card S hs
  obtain ⟨t,ht,htX,hdrop⟩ := p.gain_drop hx hq (hp.trans hlog) (4*n) (by omega)
  push_cast at hdrop
  obtain ⟨F,hFS,hsep,hmass⟩ :=
    (p.walk t).separate p μ (by positivity) hC hδ hdom hnf
  have hW : (p.walk t).H ≤ X * (q * X) :=
    (p.H_walk_le t).trans (mul_le_mul htX (hp.trans hL) p.H_nonneg hx'.le)
  have hbad := bad_cost hX hC (log_natCast_nonneg S.card) hL hW hmass
  have hsmall : (S.card : ℝ) * (X⁻¹)^q ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv]
    exact div_le_one_of_le₀ hcard (by positivity)
  exact (p.loss_scale_bound t q n ht hn (p.loss_step t hs hFS hδ hsmall hq hsep hbad)).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left hdrop (by positivity : (0:ℝ) ≤ 2*q)) _).trans
      (budget_bound hn))

end LogRank.Entropy.Law
