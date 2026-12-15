module
public import LogRank.SongZhang.Hadamard
public import LogRank.PowersEntropy.Resolution

/-! Pseudoinverse overlaps with a weighted Gram matrix, including low-rank errors. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]


def ov (ρ : State X) (A : Mat X) : ℝ := (A * pinv ρ.psd).trace

lemma ov_add (ρ : State X) (A B : Mat X) : ov ρ (A+B) = ov ρ A + ov ρ B := by
  rw [ov,ov,ov,Matrix.add_mul,trace_add]

lemma ov_sum {I : Type} (ρ : State X) (s : Finset I) (A : I → Mat X) :
    ov ρ (∑ i ∈ s, A i) = ∑ i ∈ s, ov ρ (A i) := by
  simp only [ov,Finset.sum_mul,trace_sum]

lemma ov_scale (ρ : State X) (c : ℝ) (A : Mat X) :
    ov ρ (c • A) = c * ov ρ A := by
  rw [ov,ov,Matrix.smul_mul,trace_smul,smul_eq_mul]

lemma pinv_psd (ρ : State X) : (pinv ρ.psd).PosSemidef :=
  Frame.op_psd _ fun i => inv_nonneg.mpr (ρ.eigen_nonneg i)

lemma ov_mono (ρ : State X) {A B : Mat X} (h : Dom A B) :
    ov ρ A ≤ ov ρ B := h.pair (pinv_psd ρ)

lemma ov_nonneg (ρ : State X) {A : Mat X} (ha : A.PosSemidef) :
    0 ≤ ov ρ A := psd_pair ha (pinv_psd ρ)

lemma ov_spectral (ρ : State X) (A : Mat X) :
    ov ρ A = ∑ i, (ρ.eigen i)⁻¹ * quad A (ρ.U.col i) := by
  rw [ov,pinv,Frame.trace_op]
  rfl

lemma sum_frame_quad (e : Frame X) (B : Mat X) :
    ∑ i, quad B (e.U.col i) = B.trace := by
  simpa only [e.op_one,Matrix.mul_one,one_mul] using
    (e.trace_op B (fun _ => 1)).symm

omit [DecidableEq X] in
lemma rank_mask (d : X → ℝ) (A : Mat X) : (mask d A).rank ≤ A.rank := by
  rw [mask_eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [DecidableEq X] in
lemma rank_scale (a : ℝ) (A : Mat X) : (a • A).rank ≤ A.rank := by
  calc
    _ = ((a • (1 : Mat X)) * A).rank := by rw [Matrix.smul_mul,Matrix.one_mul]
    _ ≤ _ := rank_mul_le_right _ _

/-- Trace on the support of the left side only. This ensures the last
term depends on the initial rank even when a chain of bounds grows in rank. -/
lemma restricted_trace {A B : Mat X} {s : ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : Dom A (B + s • (1 : Mat X))) :
    A.trace ≤ B.trace + s * A.rank := by
  let e := frame ha.isHermitian
  let ev := ha.isHermitian.eigenvalues
  let J := univ.filter fun i => ev i ≠ 0
  have hs : e.op ev = A := spectral ha.isHermitian
  have htr : A.trace = ∑ i ∈ J, ev i := by
    rw [← hs,Frame.op_trace]
    exact (sum_filter_ne_zero univ).symm
  have hr : A.rank = J.card := by
    rw [ha.isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  rw [htr,hr]
  calc
    _ ≤ ∑ i ∈ J, (quad B (e.U.col i) + s) := by
      refine sum_le_sum fun i _ => ?_
      have ht := h (e.U.col i)
      rw [← hs,e.op_basis,quad_plus,quad_smul,quad_one,e.col_unit,mul_one] at ht
      exact ht
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (J.card:ℝ),← sum_frame_quad e B]
      exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ J)
        fun i _ _ => quad_nonneg hb _) _

def normalize (ρ : State X) : Mat X :=
  ρ.U * diagonal (fun i => √((ρ.eigen i)⁻¹))

lemma normalize_pair (ρ : State X) :
    normalize ρ * (normalize ρ)ᵀ = pinv ρ.psd := by
  rw [normalize,transpose_mul,diagonal_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc ρ.U,diagonal_mul_diagonal]
  simp only [Real.mul_self_sqrt (inv_nonneg.mpr (ρ.eigen_nonneg _))]
  rfl

lemma normalize_dom (ρ : State X) :
    Dom ((normalize ρ)ᵀ * ρ.A * normalize ρ) 1 := by
  rw [normalize,← ρ.spectral,transpose_mul,diagonal_transpose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ ρ.Uᵀ,ρ.U_left,Matrix.mul_one,
    Matrix.mul_assoc _ ρ.Uᵀ,ρ.U_left,Matrix.mul_one,
    diagonal_mul_diagonal,diagonal_mul_diagonal,← diagonal_one]
  apply Dom.of_psd
  rw [diagonal_sub]
  refine posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr ?_
  rw [mul_right_comm,Real.mul_self_sqrt (inv_nonneg.mpr (ρ.eigen_nonneg i))]
  by_cases he : ρ.eigen i = 0
  · simp [he]
  rw [inv_mul_cancel₀ he]

lemma normalize_trace (ρ : State X) (A : Mat X) :
    ((normalize ρ)ᵀ * A * normalize ρ).trace = ov ρ A := by
  rw [trace_mul_cycle,normalize_pair,trace_mul_comm,ov]

lemma ov_restrict (ρ : State X) {A B : Mat X} {s : ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : 0 ≤ s)
    (h : Dom A (B + s • ρ.A)) : ov ρ A ≤ ov ρ B + s * A.rank := by
  have hh := h.compress (normalize ρ)
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul] at hh
  have ht := restricted_trace (psd_compress ha _) (psd_compress hb _)
    (hh.trans ((Dom.refl _).plus ((normalize_dom ρ).scale hs)))
  rw [normalize_trace,normalize_trace] at ht
  exact ht.trans (by gcongr; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

lemma ov_rank (ρ : State X) {A : Mat X} (ha : A.PosSemidef)
    (h : Dom A ρ.A) : ov ρ A ≤ A.rank := by
  have ht := ov_restrict ρ ha (B := 0) PosSemidef.zero zero_le_one (by simpa)
  simpa only [ov,Matrix.zero_mul,trace_zero,one_mul,zero_add] using ht

end LogRank.Tangent
