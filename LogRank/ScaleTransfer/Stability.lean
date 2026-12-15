module

public import LogRank.ScaleTransfer.Regularization

/-!
# Stability of scalar means under an additional change of law
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X : Type} [Fintype X] {μ ν : Law X} {f : X → ℝ}
  {K a b B σ t : ℝ}

lemma Tails.shift (h : Tails μ K a f) (hv : ∀ x, 0 < μ x → |f x| ≤ B)
    (hg : Change μ ν b) (ht : 0 < t) :
    ν.E (fun x => |f x - μ.E f|) ≤ t + 4*B*exp (b - K^a*t^2) := by
  let A x := t < |f x - μ.E f|
  have hfm := (μ.abs_E_le f).trans (μ.E_le_of_forall_le hv)
  have hb : 0 ≤ B := (abs_nonneg _).trans hfm
  have h₁ : ν.E (fun x => |f x - μ.E f|) ≤ t + 2*B*ν.prob A := by
    rw [Law.prob_E, ← Law.E_mul_left, ← ν.E_const t, ← Law.E_add]
    refine ν.E_mono fun x hx => ?_
    split
    · rw [mul_one]
      have hfx := hv x (hg.ac x hx)
      linarith [abs_sub (f x) (μ.E f)]
    next hn => rw [mul_zero,add_zero]; exact le_of_not_gt hn
  refine h₁.trans (add_le_add le_rfl ?_)
  have h₂ := (hg.prob A).trans (mul_le_mul_of_nonneg_left (h t ht) (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*B)).trans_eq ?_
  rw [sub_eq_add_neg,exp_add,neg_mul]
  ring

lemma stability_factor {r q : ℝ} (hr : 64 ≤ r) (hq : 1 ≤ q) :
    16*exp (q-q*r) ≤ r⁻¹ := by
  have hrp : 0 < r := by linarith
  have hs : 8 ≤ √r := (le_sqrt (by norm_num) hrp.le).mpr (by norm_num; exact hr)
  have hh : 1 + 2 * log r ≤ r := by
    nlinarith [log_le_twice_sqrt hrp.le,sq_sqrt hrp.le]
  rw [← log_le_log_iff (by positivity) (by positivity), log_inv, log_mul (by norm_num)
    (exp_pos _).ne', log_exp]
  linarith [log_le_log (by norm_num) (show (16:ℝ) ≤ r by linarith),
    mul_nonneg (sub_nonneg.mpr hq) (by linarith : 0 ≤ r-1)]

lemma Tails.stable_abs (h : Tails μ K a f) (hv : ∀ x, 0 < μ x → |f x| ≤ 4)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Change μ ν (K^(a-σ))) :
    ν.E (fun x => |f x - μ.E f|) ≤ 2 * K^(-σ/3) := by
  have hk : 0 < K := by linarith
  have hr : 64 ≤ K^(σ/3) := by
    rw [rpow_def_of_pos hk]
    refine le_trans ?_ (add_one_le_exp _)
    linarith [(div_le_iff₀ hσ).mp hs]
  have hq : 1 ≤ K^(a-σ) := one_le_rpow (by linarith) (sub_nonneg.mpr ha)
  have hu := h.shift hv hg (rpow_pos_of_pos hk (-σ/3))
  rw [← rpow_mul_natCast hk.le, ← rpow_add hk,
    show a + -σ/3*(2:ℕ) = (a-σ) + σ/3 by push_cast; ring,
    rpow_add hk, show -σ/3 = -(σ/3) by ring, rpow_neg hk.le] at hu
  rw [show -σ/3 = -(σ/3) by ring, rpow_neg hk.le]
  linarith only [hu,stability_factor hr hq]

lemma Tails.stable (h : Tails μ K a f) (hv : ∀ x, 0 < μ x → |f x| ≤ 4)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Change μ ν (K^(a-σ))) :
    |ν.E f - μ.E f| ≤ 2 * K^(-σ/3) := by
  have hs' := ν.abs_E_le (fun x => f x - μ.E f)
  rw [Law.E_sub,Law.E_const] at hs'
  exact hs'.trans (h.stable_abs hv hK hσ ha hs hg)

#print axioms regularization
#print axioms Tails.stable

end LogRank.ScaleTransfer
