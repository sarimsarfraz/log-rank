module

public import LogRank.TangentAlgebra.Sample

/-!
# Stable exchange pairings for the bounded test
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel

variable {I V Y : Type} [Fintype I] [Fintype V] [Fintype Y] [DecidableEq V]
  {X G : Matrix I V ℝ} {R P : Mat I} {μ : Law Y} {s : Y → V → ℝ}
  {L : Matrix Y (V × V) ℝ} {Q M η z : ℝ}

private lemma difference_cost (hq : 16 ≤ Q) {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ 1) (h₂ : b ≤ a + 1/Q^10) (hx' : x ≤ Q) :
    x * (1/Q^10 * (a+b)) + 1/Q^10 ≤ 1/Q^7 := by
  have hu : 1 ≤ Q := by linarith
  have hv : 1 / Q^10 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hu) (by positivity)
  calc
    _ ≤ Q * (1/Q^10 * 3) + 1/Q^10 := by
      exact add_le_add (mul_le_mul hx' (mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)) (by positivity) (zero_le_one.trans hu)) le_rfl
    _ = (3*Q+1) / Q^10 := by ring
    _ ≤ Q^3 / Q^10 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg Q)]
    _ = _ := by field_simp

lemma rotation_cost {A B : Matrix I Y ℝ} (e : Equiv.Perm I) (hq : 16 ≤ Q)
    (ha : fnorm A ≤ Q) (hb : fnorm (A-B) ≤ 1/Q^7) :
    ip B (rotate e B) ≤ ip A (rotate e A) + 1/Q^5 := by
  have hu : 1 ≤ Q := by linarith
  have hv : 1/Q^7 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hu) (by positivity)
  have hh : fnorm A + fnorm B ≤ Q^2 := by nlinarith [norm_change A B]
  apply sub_le_iff_le_add'.mp
  rw [← neg_sub]
  exact (((neg_le_abs _).trans (rotate_error e A B)).trans (mul_le_mul hb hh
    (add_nonneg (fnorm_nn _) (fnorm_nn _)) (by positivity))).trans_eq (by field_simp)

omit [DecidableEq V] in
lemma lift_norm {B : Matrix I V ℝ} (hb : fnorm B ≤ 1) (hl : Op L (√M)) :
    fnorm (liftPair B L) ≤ √M := by
  refine (op_fnorm_right hl.transpose _).trans (mul_le_of_le_one_right hl.nn ?_)
  rw [fnorm_kron]
  exact (mul_le_of_le_one_left (fnorm_nn _) hb).trans hb

/-- Compare simultaneously against every permutation. The approximation
uses the same covariance factor on all labels. -/
theorem sample_approx [DecidableEq I]
    (hq : 16 ≤ Q) (hM : √M ≤ Q) (hx : 0 < fnorm X)
    (hg : Op G (Q ^ 20)) (hz : 0 < z) (he : X * thetaRoot μ s = z • (R * G))
    (hn : ip (G*Gᵀ) R = 1) (hp : P.PosSemidef) (hd : Dom P R)
    (hη : fnorm X^2 * η ≤ z^2 / Q^100)
    (hl : Op L (√M)) (hs : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    let B := root hp * G
    ∃ T : Matrix I V ℝ, fnorm (B - T * thetaRoot μ s) ≤ 1/Q^10 ∧
      ∀ e : Equiv.Perm (I × I),
      ip (liftPair T (doubleSample μ s)) (rotate e (liftPair T (doubleSample μ s))) ≤
        ip (liftPair B L) (rotate e (liftPair B L)) + 1/Q^5 := by
  intro B
  have h₁ : 1 ≤ Q := by linarith
  obtain ⟨hb,hd'⟩ := weighted_copy hp hd hn
  obtain ⟨T,b,ht,hT,hk⟩ := approximate_weight_size h₁ hx hg hz he hd' hη
  refine ⟨T,hT,fun e => rotation_cost e hq ((lift_norm hb hl).trans hM) ?_⟩
  refine (paired_approximation ht hl (thetaRoot_transpose μ s) hs).trans ?_
  have h₂ := fnorm_nn B
  have h₃ := fnorm_nn (T*thetaRoot μ s)
  have h₄ := (norm_change B (T*thetaRoot μ s)).trans (add_le_add le_rfl hT)
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hT (add_nonneg h₂ h₃)) (sqrt_nonneg _)) hk).trans
      (difference_cost hq h₂ h₃ hb h₄ hM)

lemma identity_lower [DecidableEq I]
    (hq : 16 ≤ Q) (hM : √M ≤ Q) (hx : 0 < fnorm X)
    (hg : Op G (Q ^ 20)) (hz : 0 < z) (he : X * thetaRoot μ s = z • (R * G))
    (hn : ip (G*Gᵀ) R = 1) (hr : R.PosSemidef) (hη : fnorm X^2 * η ≤ z^2 / Q^100)
    (hl : Op L (√M)) (hs : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    1/16 ≤ ip (liftPair (R * G) L) (liftPair G L) + 1/Q^5 := by
  obtain ⟨T,ht,hu⟩ := sample_approx hq hM hx hg hz he hn hr (Dom.refl _) hη hl hs
  have hb : fnorm (root hr * G) = 1 := by
    have he' : fnorm (root hr * G)^2 = 1 := by rw [root_cost,ip_comm,hn]
    nlinarith [fnorm_nn (root hr * G)]
  have hk := norm_change (T * thetaRoot μ s) (root hr * G)
  rw [← fnorm_neg (_-_),neg_sub,hb] at hk
  have h₁ : 1 ≤ Q := by linarith
  have h₂ : 1 / Q^10 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ Q by linarith).trans (le_self_pow₀ h₁ (by decide)))
  have h₃ : 1/2 ≤ fnorm (T * thetaRoot μ s) := by linarith
  have hv := hu (Equiv.refl _)
  have hw := (sample_lower T μ s).trans hv
  rw [liftPair_mul R,root_pair (kron_psd hr hr),tensor_root hr hr,← liftPair_mul]
  exact le_trans (by norm_num : (1:ℝ)/16 ≤ (1/2)^4)
    ((pow_le_pow_left₀ (by norm_num) h₃ 4).trans hw)

end LogRank.TangentAlgebra

