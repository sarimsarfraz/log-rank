module
public import LogRank.Tangent.Overlap

/-! Entropy gain under a correlation Schur multiplier. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]


lemma log_test {q x y c : ℝ} (hq : 0 ≤ q) (hx : 0 < q → 0 < x)
    (hy : 0 < q → 0 < y) (hc : 0 < c) :
    q * log x - q * log y - q * log c + q ≤ (q*x/y)/c := by
  rcases hq.eq_or_lt with he|ht
  · simp [← he]
  have h := log_le_sub_one_of_pos (div_pos (div_pos (hx ht) (hy ht)) hc)
  rw [log_div (div_pos (hx ht) (hy ht)).ne' hc.ne',log_div (hx ht).ne' (hy ht).ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hq
  simp only [mul_sub,mul_div_assoc'] at hh
  linarith

/-- Apply scalar Jensen to a coupling of the two spectra. Only ratios
of positive eigenvalues occur on its support. -/
theorem gain (ρ σ : State X) (q : X → X → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i, ∑ j, q i j = σ.eigen i) (hc : ∀ j, ∑ i, q i j = ρ.eigen j)
    {C : ℝ} (hC : 0 < C) (h : ∑ i, ∑ j, q i j * ρ.eigen j / σ.eigen i ≤ C) :
    σ.H - ρ.H ≤ log C := by
  have h1 (i j : X) : 0 < q i j → 0 < ρ.eigen j := fun hv => hv.trans_le (by
    rw [← hc]
    exact single_le_sum (fun i _ => hq i _) (mem_univ i))
  have h2 (i j : X) : 0 < q i j → 0 < σ.eigen i := fun hv => hv.trans_le (by
    rw [← hr]
    exact single_le_sum (fun j _ => hq _ j) (mem_univ j))
  have ht := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => log_test (hq i j) (h1 i j) (h2 i j) hC
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,hr,σ.eigen_sum,
    ← Finset.sum_div] at ht
  rw [sum_comm] at ht
  simp only [← Finset.sum_mul,hc] at ht
  rw [State.H,State.H]
  simp only [← sum_div] at h
  linarith [div_le_one_of_le₀ h hC.le]

lemma purity_bound (ρ : State X) {C : ℝ} (hc : 0 < C)
    (ht : (ρ.A*ρ.A).trace ≤ C) : -log C ≤ ρ.H := by
  have hw := sum_le_sum (s := univ) fun i _ =>
    log_test (ρ.eigen_nonneg i) id (y := 1) (fun _ => one_pos) hc
  simp only [log_one,mul_zero,sub_zero,div_one,sum_add_distrib,sum_sub_distrib,
    ← Finset.sum_mul,ρ.eigen_sum,one_mul,← sum_div] at hw
  have he : (ρ.A*ρ.A).trace = ∑ i, ρ.eigen i * ρ.eigen i := by
    rw [← ρ.spectral]
    exact (Frame.op_mul (frame ρ.psd.isHermitian) ρ.eigen ρ.eigen ▸
      Frame.op_trace (frame ρ.psd.isHermitian) (fun i => ρ.eigen i * ρ.eigen i))
  rw [he] at ht
  rw [State.H]
  linarith [div_le_one_of_le₀ ht hc.le]

lemma schur_frame (e : Frame X) (K : Mat X) (f : X → ℝ) :
    K ⊙ e.op f = ∑ i, f i • (K ⊙ projector (e.U.col i)) := by
  ext i j
  rw [hadamard_apply,Frame.op,Matrix.mul_apply,Finset.mul_sum,Matrix.sum_apply]
  exact sum_congr rfl fun k _ => by
    rw [Matrix.mul_diagonal,transpose_apply,Matrix.smul_apply,smul_eq_mul,hadamard_apply,
      projector,vecMulVec_apply,col_apply,col_apply]
    ring

/-- Finite Gram form of the block entropy argument. -/
theorem schur_gain (ρ σ : State X) {K : Mat X}
    (hk : K.PosSemidef) (hd : ∀ i, K i i = 1) (he : K ⊙ ρ.A = σ.A)
    {C : ℝ} (hC : 0 < C) (h : ov σ (K ⊙ (ρ.A*ρ.A)) ≤ C) :
    σ.H - ρ.H ≤ log C := by
  let e := frame ρ.psd.isHermitian
  let g := frame σ.psd.isHermitian
  let B (j : X) := K ⊙ projector (e.U.col j)
  let q (i j : X) := ρ.eigen j * quad (B j) (g.U.col i)
  have hw : e.op ρ.eigen = ρ.A := ρ.spectral
  have hg : g.op σ.eigen = σ.A := σ.spectral
  have htr (j : X) : (B j).trace = 1 := by
    have hh : (B j).trace = (projector (e.U.col j)).trace := by
      simp only [trace,diag_apply,B,hadamard_apply,hd,one_mul]
    rw [hh,projector,trace_vecMulVec,e.col_unit]
  refine gain ρ σ q (fun i j => mul_nonneg (ρ.eigen_nonneg j)
    (quad_nonneg (pair_psd hk (posSemidef_projector _)) _)) ?_ ?_ hC ?_
  · intro i
    rw [← g.op_basis σ.eigen i,hg,← he,← hw,schur_frame,quad_sum]
    simp only [quad_smul]
    rfl
  · intro j
    simp only [q,← Finset.mul_sum,sum_frame_quad,htr,mul_one]
  rw [ov_spectral,← hw,e.op_mul,schur_frame] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ => ?_
  rw [quad_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [quad_smul]
  change ρ.eigen j * quad (B j) (g.U.col i) * ρ.eigen j / σ.eigen i =
    (σ.eigen i)⁻¹ * (ρ.eigen j * ρ.eigen j * quad (B j) (g.U.col i))
  ring

end LogRank.Tangent
