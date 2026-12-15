module
public import LogRank.SongZhang.Prediction
public import LogRank.SongZhang.MixedSpec

/-! Controlling both moments of a list of coefficients. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {T ι : Type} [Fintype T] [Fintype ι] [DecidableEq ι]

omit [Fintype T] [DecidableEq ι] in
lemma form_entry (a : T → ι → ℝ) (F : Mat ι) (x y : T) :
    form a F x y = a x ⬝ᵥ (F *ᵥ a y) := by
  rw [form,Matrix.mul_assoc]
  rfl

omit [DecidableEq ι] in
lemma projector_pair {F : Mat ι} (hF : Fᵀ = F) (v w : ι → ℝ) :
    (projector v * F * projector w * F).trace = (v ⬝ᵥ (F *ᵥ w))^2 := by
  rw [trace_mul_cycle,← Matrix.mul_assoc,← quad_trace]
  have h := quad_compress F (projector v) w
  rw [hF,quad_projector] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
lemma list_linear (a : T → ι → ℝ) (c : Matrix ι T ℝ) (i : ι) :
    linearList a c i = linear a (c i) := by
  ext j
  simp only [linearList,Matrix.of_apply,linear,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma list_symm (a : T → ι → ℝ) (c : Matrix ι T ℝ) (i : ι) :
    (squareList a c i)ᵀ = squareList a c i := by
  simp only [squareList,transpose_sum,transpose_smul,
    symm_of_psd (posSemidef_projector _)]

omit [DecidableEq ι] in
lemma list_quad (a : T → ι → ℝ) (c : Matrix ι T ℝ) (i : ι)
    {F : Mat ι} (hF : Fᵀ = F) :
    (squareList a c i * F * squareList a c i * F).trace = quad (pwr (form a F) 2) (c i) := by
  rw [quad_entries]
  unfold squareList
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,trace_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,pwr_apply,form_entry,projector_pair hF]
  ring

lemma list_bound (a : T → ι → ℝ) (c : Matrix ι T ℝ) (i : ι)
    {F J : Mat ι} (hF : F.PosSemidef) (h₁ : Dom 1 F) (hJ : Dom J F) :
    (squareList a c i * J * squareList a c i).trace ≤ quad (pwr (form a F) 2) (c i) := by
  rw [← list_quad a c i (symm_of_psd hF)]
  let A := squareList a c i
  have hs : Aᵀ = A := list_symm _ _ _
  have t := (hJ.compress A).trace_le
  rw [hs] at t
  have l := h₁.pair (psd_compress hF A)
  rw [hs,Matrix.one_mul,trace_mul_comm F] at l
  exact t.trans l

omit [DecidableEq ι] in
lemma hs_rows (A : Mat ι) : hs2 A = ∑ i, A i ⬝ᵥ A i := by
  simp only [hs2,dotProduct,sq]

lemma weight_rows (A : Mat ι) (σ : ι → ℝ) :
    hs2 (A * diagInv σ) = ∑ i, quad (diagInv σ * diagInv σ) (A i) := by
  have h : (diagInv σ)ᵀ = diagInv σ := diagonal_transpose _
  rw [← hs2_transpose,transpose_mul,h,hs2_cols]
  refine sum_congr rfl fun i _ => ?_
  rw [col_mul,← quad_gram,h]
  rfl

lemma trace_contraction {F H : Mat ι} (hf : F.PosSemidef) (h : Small H) :
    |(H * F).trace| ≤ F.trace := by
  let R := root hf
  have hr : Rᵀ * R = F := root_gram hf
  have hl : R * Rᵀ = F := by rw [show Rᵀ = R by exact root_symm _,root_mul]
  have cs := hs2_cs R (H * R)
  have e : hs2 R = F.trace := by rw [hs2_tr,hr]
  have l := h.hs_left R
  rw [e] at l
  rw [← Matrix.mul_assoc,trace_mul_cycle,hl,trace_mul_comm,e] at cs
  have b := cs.trans (mul_le_mul_of_nonneg_left l hf.trace_nonneg)
  nlinarith [sq_abs (H * F).trace,hf.trace_nonneg]

lemma trace_error {Z B H : Mat ι} (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (hs : ∑ i, (σ i)^2 = 1) (h : Small H) :
    ((H * (Z - B)).trace)^2 ≤ hs2 ((Z-B) * diagInv σ) := by
  have e : diagInv σ * diagonal σ = 1 := by
    rw [diagInv,diagonal_mul_diagonal,← diagonal_one]
    exact congrArg _ (funext fun i => inv_mul_cancel₀ (hσ i).ne')
  have he : hs2 (diagonal σ) = 1 := by
    rw [hs2_trace,diagonal_transpose,diagonal_mul_diagonal,trace_diagonal]
    simpa only [sq] using hs
  have t := hs2_cs (diagonal σ * H)ᵀ ((Z-B) * diagInv σ)
  rw [transpose_transpose,hs2_transpose,Matrix.mul_assoc,
    trace_mul_comm (diagonal σ),Matrix.mul_assoc H,Matrix.mul_assoc (Z-B),
    e,Matrix.mul_one] at t
  have hb := h.hs_right (diagonal σ)
  rw [he] at hb
  exact t.trans ((mul_le_mul_of_nonneg_right hb (hs2_nn _)).trans_eq (one_mul _))

lemma energy_le (B : Mat ι) (σ : ι → ℝ) (w : ℝ) :
    2*w * (∑ i, ∑ j, (B i j)^2 / σ j) ≤ w^2 * hs2 B + hs2 (B * diagInv σ) := by
  simp only [hs2,Finset.mul_sum,← sum_add_distrib,diagInv,Matrix.mul_diagonal,div_eq_mul_inv]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (w * B i j - B i j * (σ j)⁻¹)]

omit [DecidableEq ι] in
lemma near_est (Z B : Mat ι) : hs2 B ≤ 2 * hs2 Z + 2 * hs2 (Z-B) := by
  simp only [hs2,Finset.mul_sum,← sum_add_distrib,Matrix.sub_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    nlinarith [sq_nonneg (2*Z i j - B i j)]

end LogRank.SongZhang.Gram
