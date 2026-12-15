module
public import LogRank.SongOverlap.Blocks
public import LogRank.SongZhang.Inverse

/-!
# Ridge effects

At squared threshold s use the positive contraction A/(s+A) in place
of a spectral cutoff. Its trace varies monotonically in both parameters.
An auxiliary effect at s/2 factors economically through the input map.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram.Ridge
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
  {A B : Mat ι} {s t : ℝ}

def reg (s : ℝ) (A : Mat ι) := s • (1 : Mat ι) + A

def eff (s : ℝ) (A : Mat ι) := (reg s A)⁻¹ * A

def frac (s x : ℝ) := x / (s+x)

omit [Fintype ι] in
lemma reg_pd (hs : 0 < s) (hA : A.PosSemidef) : (reg s A).PosDef :=
  (PosDef.one.smul hs).add_posSemidef hA

lemma reg_op (e : Frame ι) (s : ℝ) (f : ι → ℝ) :
    reg s (e.op f) = e.op (fun i => s+f i) := by
  rw [reg,← e.op_one,e.op_scale,e.op_add]
  simp only [mul_one]

lemma eff_op (e : Frame ι) (hs : 0 < s) {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    eff s (e.op f) = e.op (fun i => frac s (f i)) := by
  rw [eff,reg_op,e.op_inverse (fun i => add_pos_of_pos_of_nonneg hs (h i)),e.op_mul]
  exact congrArg _ (funext fun i => by rw [frac,div_eq_mul_inv,mul_comm])

lemma eff_eq (hs : 0 < s) (hA : A.PosSemidef) :
    eff s A = (frame hA.isHermitian).op (fun i => frac s (hA.isHermitian.eigenvalues i)) := by
  simpa only [spectral] using eff_op (frame hA.isHermitian) hs (spectral_nn hA)

lemma eff_psd (hs : 0 < s) (hA : A.PosSemidef) : (eff s A).PosSemidef := by
  rw [eff_eq hs hA]
  refine Frame.op_psd _ fun i => ?_
  have he := spectral_nn hA i
  unfold frac
  positivity

lemma eff_small (hs : 0 < s) (hA : A.PosSemidef) : Dom (eff s A) 1 := by
  rw [eff_eq hs hA,← (frame hA.isHermitian).op_one]
  refine Frame.op_dom _ fun i => ?_
  have he := spectral_nn hA i
  rw [frac,div_le_iff₀ (by positivity)]
  linarith

lemma eff_le (hs : 0 < s) (hA : A.PosSemidef) : Dom (eff s A) (s⁻¹ • A) := by
  rw [eff_eq hs hA]
  conv_rhs => rw [← spectral hA.isHermitian,Frame.op_scale]
  refine Frame.op_dom _ fun i => ?_
  have he := spectral_nn hA i
  rw [frac,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left he hs (le_add_of_nonneg_right he)

lemma eff_compl (hs : 0 < s) (hA : A.PosSemidef) :
    1 - eff s A = s • (reg s A)⁻¹ := by
  have he := left_inv (reg_pd hs hA)
  change (reg s A)⁻¹ * (s • (1 : Mat ι) + A) = 1 at he
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one] at he
  exact sub_eq_of_eq_add he.symm

lemma eff_mono (hs : 0 < s) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hab : Dom A B) : Dom (eff s A) (eff s B) := by
  have he : Dom (reg s A) (reg s B) := (Dom.refl _).plus hab
  have h := (he.inverse (reg_pd hs hA) (reg_pd hs hB)).scale hs.le
  rw [← eff_compl hs hA,← eff_compl hs hB] at h
  intro v
  have hv := h v
  rw [quad_sub,quad_sub] at hv
  linarith

lemma eff_scale (ht : 0 < t) (hts : t ≤ s) (hA : A.PosSemidef) :
    Dom (eff s A) (eff t A) := by
  rw [eff_eq (ht.trans_le hts) hA,eff_eq ht hA]
  refine Frame.op_dom _ fun i => ?_
  have he := spectral_nn hA i
  exact div_le_div_of_nonneg_left he (by positivity) (add_le_add_left hts _)

lemma ready_of_trace (hs : 0 < s) (hA : A.PosSemidef) (ht : (eff s A).trace ≤ 1/2) :
    Dom A (s • (1 : Mat ι)) := by
  rw [eff_eq hs hA,Frame.op_trace] at ht
  rw [← spectral hA.isHermitian,← (frame hA.isHermitian).op_one,Frame.op_scale]
  refine Frame.op_dom _ fun i => ?_
  have he := spectral_nn hA i
  have hi := (single_le_sum (f := fun j => frac s (hA.isHermitian.eigenvalues j))
    (fun j _ => by have := spectral_nn hA j; unfold frac; positivity) (mem_univ i)).trans ht
  rw [frac,div_le_iff₀ (by positivity)] at hi
  linarith

lemma residual (hs : 0 < s) (hA : A.PosSemidef) :
    A * (1-eff s A) = s • eff s A := by
  rw [eff_eq hs hA]
  conv_lhs => lhs; rw [← spectral hA.isHermitian]
  rw [← (frame hA.isHermitian).op_one,Frame.op_sub,Frame.op_mul,Frame.op_scale]
  refine congrArg _ (funext fun i => ?_)
  have hi := spectral_nn hA i
  unfold frac
  field_simp
  ring

private lemma scalar_small {x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    frac (s/2) x * frac (s/2) x ≤ frac s x := by
  unfold frac
  field_simp
  nlinarith [mul_nonneg hx (sq_nonneg s)]

private lemma scalar_floor {x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    5 * frac s x ≤ 4 * (frac (s/2) x * frac (s/2) x) + frac (s/64) x := by
  unfold frac
  field_simp
  have h : 0 ≤ 252*x^2 - 4*s*x + 59*s^2 := by
    nlinarith [sq_nonneg (2*x-s)]
  nlinarith [mul_nonneg (mul_nonneg hx hs.le) h]

lemma half_small (hs : 0 < s) (hA : A.PosSemidef) :
    Dom ((eff (s/2) A)ᵀ * eff (s/2) A) (eff s A) := by
  rw [symm_of_psd (eff_psd (by positivity) hA),eff_eq hs hA,
    eff_eq (by positivity : 0 < s/2) hA,Frame.op_mul]
  exact Frame.op_dom _ fun i => scalar_small hs (spectral_nn hA i)

lemma half_trace (hs : 0 < s) (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Dom A B) :
    5 * (eff s A).trace ≤
      4 * ((eff (s/2) A)ᵀ * eff (s/2) A).trace + (eff (s/64) B).trace := by
  refine le_trans ?_ (add_le_add_right (eff_mono (by positivity : 0 < s/64) hA hB h).trace_le _)
  rw [symm_of_psd (eff_psd (by positivity) hA),eff_eq hs hA,
    eff_eq (by positivity : 0 < s/2) hA,eff_eq (by positivity : 0 < s/64) hA,Frame.op_mul]
  simp only [Frame.op_trace,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => scalar_floor hs (spectral_nn hA i)

private lemma inv_cost (hs : 0 < s) (hA : A.PosSemidef) :
    s * (eff (s/2) A * (reg (s/2) A)⁻¹).trace ≤ 4 * (eff s A).trace := by
  let e := frame hA.isHermitian
  let f := hA.isHermitian.eigenvalues
  have ha : A = e.op f := (spectral hA.isHermitian).symm
  have hf (i) : 0 ≤ f i := spectral_nn hA i
  rw [ha,eff_op e (by positivity : 0 < s/2) hf,eff_op e hs hf,reg_op,
    e.op_inverse (fun i => add_pos_of_pos_of_nonneg (by positivity) (hf i)),
    e.op_mul,e.op_trace,e.op_trace,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hx := hf i
  unfold frac
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (f i)) hs.le, pow_nonneg hx 3]

def fitter (B : Matrix X ι ℝ) (s : ℝ) := (reg (s/2) (Bᵀ*B))⁻¹ * Bᵀ

lemma fitter_mul (B : Matrix X ι ℝ) (s : ℝ) :
    fitter B s * B = eff (s/2) (Bᵀ*B) := by rw [fitter,Matrix.mul_assoc,eff]

lemma fitter_cost (B : Matrix X ι ℝ) (hs : 0 < s) :
    s * hs2 (fitter B s) ≤ 4 * (eff s (Bᵀ*B)).trace := by
  rw [hs2_trace]
  have ht : (fitter B s)ᵀ = B * (reg (s/2) (Bᵀ*B))⁻¹ := by
    rw [fitter,transpose_mul,transpose_transpose,inv_symm (reg_pd (by positivity) (gram_psd _))]
  rw [ht,← Matrix.mul_assoc,fitter_mul]
  exact inv_cost hs (gram_psd _)

lemma residual_cost (B : Matrix X ι ℝ) (hs : 0 < s)
    {W : Mat ι} (hw : Wᵀ * W = 1 - eff s (Bᵀ*B)) :
    hs2 (B * Wᵀ) = s * (eff s (Bᵀ*B)).trace := by
  rw [hs2_tr,transpose_mul,transpose_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc W Bᵀ,trace_mul_cycle,hw,trace_mul_comm,residual hs (gram_psd _),
    trace_smul,smul_eq_mul]

end LogRank.SongZhang.Gram.Ridge
