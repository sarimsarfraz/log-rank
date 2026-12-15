module
public import LogRank.TangentShift.Spec
public import LogRank.PowersEntropy.DPI.Overlap

/-! Entropy and cross-entropy against a truncated logarithm. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {ρ η : State I} {t : ℝ}

lemma card_one (η : State I) : (1:ℝ) ≤ Fintype.card I := by
  obtain ⟨i,_⟩ := η.spectrum.exists_pos
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩

def regular (η : State I) (i : I) := max (η.eigen i) (Fintype.card I : ℝ)⁻¹

def boundedLog (η : State I) : Mat I :=
  (frame η.psd.isHermitian).op (fun i => log (regular η i))

lemma regular_pos (η : State I) (i : I) : 0 < regular η i :=
  lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans_le (card_one η))) (le_max_right _ _)

lemma regular_sum (η : State I) : ∑ i, regular η i ≤ 2 := by
  have hh := zero_lt_one.trans_le (card_one η)
  calc
    _ ≤ ∑ i, (η.eigen i + (Fintype.card I : ℝ)⁻¹) :=
      sum_le_sum fun i _ => max_le
        (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (η.eigen_nonneg i))
    _ = _ := by
      rw [sum_add_distrib,η.eigen_sum,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hh.ne']
      norm_num

lemma cross_point {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y - x * log x ≤ y-x := by
  rcases hx.eq_or_lt with hh|hh
  · simp [← hh,hy.le]
  have h := log_le_sub_one_of_pos (div_pos hy hh)
  rw [log_div hy.ne' hh.ne'] at h
  have ht := mul_le_mul_of_nonneg_left h hx
  rw [mul_sub x (y/x) 1,mul_div_cancel₀ _ hh.ne'] at ht
  linarith

lemma cross (ρ η : State I) : ρ.H + (ρ.A * boundedLog η).trace ≤ 1 := by
  have he : (-ρ.H) = ∑ i, ∑ j, DPI.weight ρ η i j * log (ρ.eigen i) :=
    (DPI.weighted_log_left ρ η).symm
  have hn : (ρ.A * boundedLog η).trace =
      ∑ i, ∑ j, DPI.weight ρ η i j * log (regular η j) :=
    (DPI.weighted_right ρ η _).symm
  rw [add_comm,← sub_neg_eq_add,hn,he,← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, ((regular η j * DPI.overlap ρ η j i ^ 2) - DPI.weight ρ η i j) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      unfold DPI.weight
      linarith only [mul_le_mul_of_nonneg_right
        (cross_point (ρ.eigen_nonneg i) (regular_pos η j)) (sq_nonneg (DPI.overlap ρ η j i))]
    _ ≤ 1 := by
      simp only [sum_sub_distrib,DPI.weight_sum]
      rw [sum_comm]
      have hh (j : I) : ∑ i, DPI.overlap ρ η j i ^ 2 = 1 := by
        have hh := DPI.overlap_norm η ρ j
        have ho : DPI.overlap ρ η = (DPI.overlap η ρ)ᵀ := by
          rw [DPI.overlap,DPI.overlap,transpose_mul,transpose_transpose]
        rw [ho]
        exact hh
      simp only [← mul_sum,hh,mul_one]
      linarith [regular_sum η]

end LogRank.TangentShift
