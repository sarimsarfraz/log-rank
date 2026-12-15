module

public import LogRank.TangentAlgebra.Witness

/-!
# The one-sided nuclear inequality on homogeneous tensors
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel
variable {a : ℕ} {W V Y : Type} [Fintype W] [Fintype V] [Fintype Y]
  {M η z : ℝ} {μ : Law Y} {s : Y → V → ℝ}
  {X : Matrix (Fin a → W) V ℝ} {L : Matrix Y (V × V) ℝ}

lemma merge_contraction (W : Type) [Fintype W] (a : ℕ) : Small (merge W a a) :=
  symm_small.comp (push_small (appendEquiv W a a).injective)

lemma undo_whitening [DecidableEq V]
    (ht : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    nuclear (merge W a a * liftPair (X * thetaRoot μ s) L) ≤
      nuclear (merge W a a * liftPair X (doubleSample μ s)) + fnorm X ^ 2 * η := by
  let S := doubleSample μ s
  let S₀ := L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)
  have he : merge W a a * liftPair (X * thetaRoot μ s) L =
      merge W a a * liftPair X S - merge W a a * liftPair X (S-S₀) := by
    rw [paired_root X L (thetaRoot_transpose μ s)]
    unfold liftPair
    rw [transpose_sub,Matrix.mul_sub,Matrix.mul_sub,sub_sub_cancel]
  rw [he]
  refine (ScaleNuclear.sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (contract_left _ (merge_contraction _ _)).trans ?_
  refine (schatten _ _).trans ?_
  rw [fnorm_kron,← sq]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

lemma homogeneous_error {N : ℝ} (h : N^2 ≤ z^2 * budget a) (M : ℝ) :
    N^2 / size a M^200 ≤ z^2 / size a M^100 := by
  have hs := size_positive a M
  have hb := ((budget_base a M).trans
    (pow_le_pow_left₀ (zero_le_one.trans (base_one _ _)) (size_base _ _) 3)).trans
      (pow_le_pow_right₀ (size_one a M) (by norm_num : 3 ≤ 100))
  calc
    _ ≤ (z^2 * size a M^100) / size a M^200 := div_le_div_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) (by positivity)
    _ = _ := by field_simp

private lemma final_scalar {P Q x y : ℝ} (hp : 16 ≤ P) (hq : P ≤ Q)
    (hx : x ≤ z^2 / Q^100) (hy : z^2/(32 * P) ≤ Q^41 * (y + x)) :
    z^2 / Q^100 ≤ y := by
  have hu : 0 < P := by linarith
  have hv : 0 < Q := hu.trans_le hq
  have hu' : 1 ≤ Q := by linarith
  have hk : 64 * P * Q^41 ≤ Q^100 := by
    calc
      _ ≤ Q^2 * Q * Q^41 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith : 64 ≤ Q^2)
          hq hu.le (sq_nonneg _)) (by positivity)
      _ = Q^44 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu' (by norm_num)
  have hl : Q^41 * (z^2 / Q^100 + z^2 / Q^100) ≤ z^2 / (32*P) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (64 * P * Q^41) * (z^2 / Q^100) := by ring
      _ ≤ Q^100 * (z^2 / Q^100) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by field_simp
  have ht := le_of_mul_le_mul_left (hl.trans hy) (by positivity)
  linarith only [ht,hx]

/-- No lower bound on the covariance eigenvalues is needed. The case
of a vanishing weighted input is included. -/
theorem homogeneous [DecidableEq V] (ha : 1 ≤ a) (hr : Relative μ s M η)
    (hs : SymmetricRows X)
    (hη : fnorm X^2 * η ≤ nuclear (X * thetaRoot μ s)^2 / size a M^200) :
    nuclear (X * thetaRoot μ s)^2 / size a M^200 ≤
      nuclear (merge W a a * liftPair X (doubleSample μ s)) := by
  by_cases hf : X * thetaRoot μ s = 0
  · rw [hf,ScaleNuclear.zero,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact ScaleNuclear.nonneg _
  have : Nonempty (Fin a → W) := by
    by_contra! hh
    exact hf (Matrix.ext fun i => isEmptyElim i)
  have hx : 0 < fnorm X := fnorm_pos.mpr fun h => hf (by rw [h,Matrix.zero_mul])
  have hc : Fintype.card (Fin a) ≤ TangentAlgebra.scale a M :=
    (Fintype.card_fin _).trans_le ((Nat.le_succ _).trans (scale_degree _ _))
  obtain ⟨D,G,z,h,hz,he,hn⟩ := certificate hc (hs.right _) hf
  rw [Fintype.card_fin] at hn
  have h₁ := homogeneous_error hn M
  have h₂ := hη.trans h₁
  obtain ⟨L,hl,ht⟩ := hr.whiten
  have hv := h.scaled_bound ha hr.hM hx hs hz he h₂ hl ht
  exact h₁.trans (final_scalar (base_large ha M) (size_base _ _) h₂ (hv.trans
    (mul_le_mul_of_nonneg_left (undo_whitening ht) (pow_nonneg (size_positive a M).le _))))

end LogRank.TangentAlgebra

