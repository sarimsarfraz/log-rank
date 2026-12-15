module
public import LogRank.Fourier

/-! Rank over ℝ equals complex Fourier sparsity, with no loss from scalar extension. -/
@[expose] public section
noncomputable section
namespace LogRank

open Matrix
open scoped Classical

lemma rank_complexify {I : Type} [Fintype I] (M : Matrix I I ℝ) :
    (Complex.ofRealHom.mapMatrix M).rank = M.rank := by
  obtain ⟨L, R, d, hM⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hu (T : List (TransvectionStruct I ℝ)) : (T.map TransvectionStruct.toMatrix).prod.det ≠ 0 := by
    rw [TransvectionStruct.det_toMatrix_prod]
    exact one_ne_zero
  have hu' (T : List (TransvectionStruct I ℝ)) :
      (Complex.ofRealHom.mapMatrix (T.map TransvectionStruct.toMatrix).prod).det ≠ 0 := by
    rw [← RingHom.map_det, TransvectionStruct.det_toMatrix_prod, map_one]
    exact one_ne_zero
  have hd : Complex.ofRealHom.mapMatrix (diagonal d) = diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hM, map_mul, map_mul, rank_mul_eq_left_of_det_ne_zero _ _ (hu' R),
    rank_mul_eq_right_of_det_ne_zero _ _ (hu' L), rank_mul_eq_left_of_det_ne_zero _ _ (hu R),
    rank_mul_eq_right_of_det_ne_zero _ _ (hu L), hd, rank_diagonal, rank_diagonal]
  simp

theorem rank_identity : RankIdentity := by
  intro G instG instF f
  let W : Matrix (AddChar G ℂ) G ℂ := Matrix.of fun s x => s x
  let D := diagonal (coeff f)
  have hfac : Complex.ofRealHom.mapMatrix (additionMatrix f) = Wᵀ * D * W := by
    ext x y
    change (sign (f (x + y)) : ℂ) = _
    rw [fourier_inversion_full, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddChar.map_add_eq_mul, show (Wᵀ * D) x s = W s x * coeff f s from
      Matrix.mul_diagonal (coeff f) Wᵀ x s]
    change coeff f s * (s x * s y) = s x * coeff f s * s y
    ring
  have hW : W.rank = Fintype.card (AddChar G ℂ) :=
    LinearIndependent.rank_matrix (M := W) (AddChar.linearIndependent G ℂ)
  have ht : Wᵀ.rank = Fintype.card (AddChar G ℂ) := W.rank_transpose.trans hW
  have hd : D.rank = sparsity f := by
    simp [D, rank_diagonal, Fintype.card_subtype, sparsity, support]
  rw [← rank_complexify, hfac, ← hd]
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have h₁ := rank_mul_ge Wᵀ D
  have h₂ := rank_mul_ge (Wᵀ * D) W
  omega

end LogRank
