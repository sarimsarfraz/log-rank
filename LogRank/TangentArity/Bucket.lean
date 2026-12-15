module
public import LogRank.TangentArity.Overlap
public import LogRank.PowersBlocks.Slices

/-! Bounds for the effective size of all spectral buckets, including the bottom one. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real
open PowersBlocks.Compression PowersBlocks.Second
open scoped Classical Matrix

lemma height_bound {b : ℕ} (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    height (index b x) ≤ exp 1 * x + 1/b := by
  by_cases hl : log (b*x) ≤ 0
  · have he : height (index b x) = 1 / b := by simp [height,index,Nat.ceil_eq_zero.mpr hl]
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hb
  have h : 0 < x := hx.lt_of_ne fun h => hl (by rw [← h,mul_zero,log_zero])
  have hv : ((index b x).val:ℝ) ≤ log (b*x)+1 :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.ceil_lt_add_one (le_of_not_ge hl)).le
  apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ (1:ℝ)/b))
  unfold height
  rw [div_le_iff₀ hp]
  apply (exp_le_exp.mpr hv).trans_eq
  rw [exp_add,exp_log (by positivity)]
  ring

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma height_weight (ξ : State κ) :
    ∑ j, height j * ((slices ξ).F j).trace ≤ 5 := by
  have he (j : Bin κ) : ((slices ξ).F j).trace =
      ∑ i : κ, if code ξ i = j then (1:ℝ) else 0 :=
    (Spectrum.ofState ξ).rot_trace _
  simp only [he,Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  have hb := dimension ξ
  have h := sum_le_sum (s := univ) fun i _ => height_bound hb (ξ.eigen_nonneg i)
  rw [sum_add_distrib,← mul_sum,ξ.eigen_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_one_div,div_self (by positivity),mul_one] at h
  refine h.trans ?_
  have h₀ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h₀
  have h₁ : exp 1 ≤ 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, ← le_log_iff_exp_le (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith only [h₀]
  linarith only [h₁]

omit [DecidableEq κ] in
lemma trace_embed_one (Y : Mat κ) :
    (embedMat (ι := ι) Y).trace = Fintype.card ι * Y.trace := by
  simp [trace,Fintype.sum_prod_type,embedMat]

lemma dimension_first (ρ : State (ι × κ)) : 0 < Fintype.card ι := by
  have h := dimension ρ
  rw [Fintype.card_prod] at h
  exact Nat.pos_of_mul_pos_right h

lemma height_total (ρ : State (ι × κ)) :
    ∑ j, height j / Fintype.card ι * ((test ρ).F j).trace ≤ 5 := by
  refine le_trans (le_of_eq ?_) (height_weight ρ.marginal)
  refine sum_congr rfl fun j _ => ?_
  change _ * (embedMat (ι := ι) ((slices ρ.marginal).F j)).trace = _
  have hi : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (dimension_first ρ)
  rw [trace_embed_one,← mul_assoc,div_mul_cancel₀ _ hi.ne']

lemma joint_trace (ρ : State ι) {α : Type} [Fintype α] (Q : Measurement α ι)
    (j : α) : ∑ i, quad (Q.F j) (ρ.U.col i) = (Q.F j).trace := by
  simp_rw [quad_col]
  change (ρ.Uᵀ * Q.F j * ρ.U).trace = _
  rw [trace_mul_cycle,ρ.U_right,one_mul]

end LogRank.TangentArity

