module
public import LogRank.SongZhang.Gaussian

/-! A first-moment entropy bound for weighted Gaussian kernels.

Each homogeneous term of degree m is a sum of at most d^m outer
products. Testing it against the negative log of the full kernel
costs its trace times m log(2d), plus a geometric error. This removes
both the bounded-norm and support-size assumptions on the point set. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι J : Type} [Fintype X] [Fintype ι] [Fintype J]

lemma scalar_log_cost {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) :
    -log u ≤ c + exp (-c) * u⁻¹ := by
  rcases hu.eq_or_lt with h|h
  · simpa [← h] using hc
  have t := log_le_sub_one_of_pos (div_pos (exp_pos (-c)) h)
  rw [log_div (exp_pos _).ne' h.ne',log_exp,div_eq_mul_inv] at t
  linarith

section
variable [DecidableEq X] (ρ : State X)

lemma log_cost {c : ℝ} (hc : 0 ≤ c) :
    Dom (-ρ.logM) (c • (1 : Mat X) + exp (-c) • pinv ρ.psd) := by
  let e := frame ρ.psd.isHermitian
  have h : ρ.logM = e.op (fun i => log (ρ.eigen i)) := rfl
  have h' : pinv ρ.psd = e.op (fun i => (ρ.eigen i)⁻¹) := rfl
  rw [h,h',← e.op_one,← zero_sub (e.op _),← e.op_zero,Frame.op_sub,e.op_scale,e.op_scale,e.op_add]
  apply Frame.op_dom
  intro i
  simpa only [zero_sub,mul_one] using scalar_log_cost (ρ.eigen_nonneg i) hc

lemma leverage_le {v : X → ℝ} (h : Dom (projector v) ρ.A) :
    quad (pinv ρ.psd) v ≤ 1 := by
  have t := h (pinv ρ.psd *ᵥ v)
  rw [quad_projector,← quad_compress,pinv_symm,pinv_left,← quad] at t
  nlinarith

lemma cost_projector {v : X → ℝ} (h : Dom (projector v) ρ.A) {c : ℝ} (hc : 0 ≤ c) :
    -(projector v * ρ.logM).trace ≤ c * (projector v).trace + exp (-c) := by
  have t := log_cost ρ hc v
  rw [quad_plus,quad_smul,quad_smul,quad_one,quad_trace,Matrix.neg_mul,trace_neg,
    trace_mul_comm] at t
  rw [show (projector v).trace = v ⬝ᵥ v from trace_vecMulVec _ _]
  exact t.trans (add_le_add le_rfl (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (leverage_le ρ h) (exp_pos (-c)).le))

lemma cost_ensemble {A : Mat X} (h : Dom A ρ.A) (w : J → X → ℝ)
    (he : A = ∑ j, projector (w j)) {c : ℝ} (hc : 0 ≤ c) :
    -(A * ρ.logM).trace ≤ c * A.trace + Fintype.card J * exp (-c) := by
  have t (j : J) : Dom (projector (w j)) ρ.A := by
    refine Dom.trans ?_ h
    intro v
    rw [he,quad_sum]
    exact single_le_sum (f := fun j => quad (projector (w j)) v)
      (fun i _ => quad_nonneg (posSemidef_projector _) _) (mem_univ j)
  have s := sum_le_sum (s := univ) fun j _ => cost_projector ρ (t j) hc
  rw [sum_neg_distrib,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at s
  rwa [he,Finset.sum_mul,trace_sum,trace_sum]
end

def band (p : Law X) (z : X → ι → ℝ) (a : ℝ) (m : ℕ) : Mat X :=
  mask (fun x => √(p x) * env z a x) (coeff a m • pwr (gram z) m)

lemma band_le (p : Law X) (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    Dom (band p z a m) (kernel p z ha).A := by
  simp only [kernel,gauss_mask,mask_mask,band]
  exact (box_single (psd_gram z) ha _).mask _

lemma band_repr (p : Law X) (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∃ w : (Fin m → ι) → X → ℝ, band p z a m = ∑ j, projector (w j) := by
  let t (x : X) := tensorVec (I := Fin m) (fun _ => z x)
  let d (x : X) := √(p x) * env z a x
  refine ⟨fun j x => d x * √(coeff a m) * t x j, ?_⟩
  ext x y
  have he : t x ⬝ᵥ t y = (z x ⬝ᵥ z y)^m := by
    rw [show t x = tensorVec (I := Fin m) (fun _ => z x) by rfl,
      show t y = tensorVec (I := Fin m) (fun _ => z y) by rfl,tensorVec_dot]
    simp
  rw [band,mask_apply,Matrix.smul_apply,smul_eq_mul,pwr_apply,gram_apply,← he,Matrix.sum_apply]
  change d x * (coeff a m * (t x ⬝ᵥ t y)) * d y = _
  rw [dotProduct,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [projector,vecMulVec_apply]
  linear_combination -d x * d y * t x j * t y j * sq_sqrt (coeff_nn ha m)

lemma band_entry (p : Law X) (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (x y : X) :
    HasSum (fun m => band p z a m x y) ((kernel p z ha).A x y) := by
  simp only [kernel,gauss_mask,mask_mask,band,mask_apply,box,of_apply,Real.exp_eq_exp_ℝ]
  refine HasSum.mul_right _ (HasSum.mul_left _ ?_)
  exact (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun m => by
    rw [Matrix.smul_apply,smul_eq_mul,pwr_apply,coeff,mul_pow,div_mul_eq_mul_div]

lemma band_trace (p : Law X) (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (B : Mat X) :
    HasSum (fun m => (band p z a m * B).trace) ((kernel p z ha).A * B).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => (band_entry p z ha i j).mul_right _

lemma series_mass (u : ℝ) :
    HasSum (fun m : ℕ => (m: ℝ) * coeff u m) (u * exp u) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Real.exp_eq_exp_ℝ]
  refine ((NormedSpace.expSeries_div_hasSum_exp u).mul_left u).congr_fun fun m => ?_
  rw [coeff,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

lemma band_weighted (p : Law X) (z : X → ι → ℝ) (a : ℝ) :
    HasSum (fun m : ℕ => (m:ℝ) * (band p z a m).trace)
      (a * p.E (fun x => z x ⬝ᵥ z x)) := by
  simp only [Law.E,trace,diag_apply,Finset.mul_sum]
  refine hasSum_sum fun x _ => ?_
  let u := a * (z x ⬝ᵥ z x)
  have he : env z a x ^ 2 = exp (-u) := by
    rw [env,sq,← exp_add]
    unfold u
    congr 1
    ring
  have h := ((series_mass u).mul_right (exp (-u))).mul_left (p x)
  rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at h
  convert h.congr_fun (g := fun m : ℕ => (m: ℝ) * band p z a m x x) (fun m => ?_) using 1
  · unfold u
    ring
  rw [band,mask_apply,Matrix.smul_apply,smul_eq_mul,pwr_apply,gram_apply,← he,coeff,coeff]
  unfold u
  rw [mul_pow]
  linear_combination (m:ℝ) * env z a x ^ 2 * (a^m/(m.factorial:ℝ)) *
    (z x ⬝ᵥ z x)^m * sq_sqrt (p.nn x)

theorem entropy_bound [DecidableEq X] (p : Law X) (z : X → ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) {d : ℝ} (hd : (Fintype.card ι:ℝ) ≤ d) (hd' : 1 ≤ d) :
    (kernel p z ha).H ≤ log (2*d) * (a * p.E (fun x => z x ⬝ᵥ z x)) + 2 := by
  have hd0 : 0 < d := by linarith
  let ρ := kernel p z ha
  have h := (band_trace p z ha ρ.logM).neg
  rw [show kernel p z ha = ρ by rfl,ρ.trace_log_self,neg_neg] at h
  have g : HasSum (fun m : ℕ => (1/2:ℝ)^m) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  refine hasSum_le (fun m => ?_) h (((band_weighted p z a).mul_left (log (2*d))).add g)
  obtain ⟨w,hw⟩ := band_repr p z ha m
  have t := cost_ensemble ρ (band_le p z ha m) w hw
    (mul_nonneg (Nat.cast_nonneg m) (log_nonneg (by linarith : (1:ℝ) ≤ 2*d)))
  refine t.trans (add_le_add (by ring_nf; exact le_rfl) ?_)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,exp_neg,exp_nat_mul,exp_log (by positivity),
    ← inv_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by field_simp; linarith) _

end LogRank.SongZhang.Gram
