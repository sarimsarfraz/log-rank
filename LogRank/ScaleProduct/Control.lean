module

public import LogRank.ScaleProduct.Linear

/-!
# Stability and directional variance for a complex vector field
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X U : Type} [Fintype X] [Fintype U] {μ ν : Law X} {K q : ℝ}
  {f : X → U → ℂ}

structure Controlled (μ : Law X) (K : ℝ) (f : X → U → ℂ) : Prop where
  bound : ∀ x, 0 < μ x → cnorm (f x) ≤ 1
  re : LinearTests μ K (fun x => reVec (f x))
  im : LinearTests μ K (fun x => imVec (f x))

lemma Controlled.mean (h : Controlled μ K f) : cnorm (cmean μ f) ≤ 1 :=
  cmean_bound h.bound

lemma tick_pos (hk : 2 ≤ K) : 0 < tick K := rpow_pos_of_pos (by linarith) _

lemma Controlled.real_abs (h : Controlled μ K f) (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    (hc : Change μ ν (K^(base/32))) {z : U → ℝ} (hz : vnorm z ≤ 1) :
    ν.E (fun x => |reVec (f x) ⬝ᵥ z - μ.E (fun y => reVec (f y) ⬝ᵥ z)|) ≤ 2 * tick K :=
  h.re.abs (fun x hx => (part_bound _).1.trans (h.bound x hx)) hk hr hq hc hz

lemma Controlled.imag_abs (h : Controlled μ K f) (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    (hc : Change μ ν (K^(base/32))) {z : U → ℝ} (hz : vnorm z ≤ 1) :
    ν.E (fun x => |imVec (f x) ⬝ᵥ z - μ.E (fun y => imVec (f y) ⬝ᵥ z)|) ≤ 2 * tick K :=
  h.im.abs (fun x hx => (part_bound _).2.trans (h.bound x hx)) hk hr hq hc hz

theorem Controlled.stable (h : Controlled μ K f) (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q) :
    Stable μ K f := by
  intro ν hc
  have ht := tick_pos hk
  have hr' : vnorm (reVec (cmean μ f - cmean ν f)) ≤ 2 * tick K := by
    apply vnorm_dual (by positivity)
    intro z hz
    have hs := (ν.abs_E_le _).trans (h.real_abs hk hr hq hc hz)
    rw [Law.E_sub,Law.E_const] at hs
    rw [re_sub,sub_dotProduct,cmean_re,cmean_re,abs_sub_comm]
    exact hs
  have hi : vnorm (imVec (cmean μ f - cmean ν f)) ≤ 2 * tick K := by
    apply vnorm_dual (by positivity)
    intro z hz
    have hs := (ν.abs_E_le _).trans (h.imag_abs hk hr hq hc hz)
    rw [Law.E_sub,Law.E_const] at hs
    rw [im_sub,sub_dotProduct,cmean_im,cmean_im,abs_sub_comm]
    exact hs
  refine le_trans ?_ (hr.stability hk hq)
  apply le_of_sq_le_sq _ (by positivity)
  rw [cnorm_parts]
  exact (add_le_add (pow_le_pow_left₀ (vnorm_nn _) hr' 2)
    (pow_le_pow_left₀ (vnorm_nn _) hi 2)).trans (by nlinarith [sq_nonneg (tick K)])

lemma Controlled.abs (h : Controlled μ K f) (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    {z : U → ℝ} (hz : vnorm z ≤ 1) :
    μ.E (fun x => ‖(f x - cmean μ f) ⬝ᵥ lift z‖) ≤ 4 * tick K := by
  have hc : Change μ μ (K^(base/32)) := fun x =>
    le_mul_of_one_le_left (μ.nn x) (one_le_exp_iff.mpr (rpow_pos_of_pos (by linarith) _).le)
  calc
    _ ≤ μ.E (fun x => |reVec (f x) ⬝ᵥ z - μ.E (fun y => reVec (f y) ⬝ᵥ z)| +
        |imVec (f x) ⬝ᵥ z - μ.E (fun y => imVec (f y) ⬝ᵥ z)|) := by
      refine μ.E_mono fun x _ => ?_
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [re_dot,im_dot,re_sub,im_sub,sub_dotProduct,sub_dotProduct,cmean_re,cmean_im]
    _ ≤ _ := by
      rw [Law.E_add]
      linarith only [h.real_abs hk hr hq hc hz,h.imag_abs hk hr hq hc hz]

lemma Controlled.variance_unit (h : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) {z : U → ℝ} (hz : vnorm z ≤ 1) :
    μ.E (fun x => ‖(f x - cmean μ f) ⬝ᵥ lift z‖^2) ≤ error K ^ 2 := by
  refine le_trans ?_ (error_sq hk)
  calc
    _ ≤ μ.E (fun x => 2 * ‖(f x - cmean μ f) ⬝ᵥ lift z‖) := by
      refine μ.E_mono fun x hx => ?_
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (cs _ _).trans
      rw [cnorm_lift]
      refine (mul_le_of_le_one_right (cnorm_nn _) hz).trans ?_
      exact (cnorm_sub _ _).trans ((add_le_add (h.bound x hx) h.mean).trans_eq (by norm_num))
    _ ≤ _ := by
      rw [Law.E_mul_left]
      linarith only [h.abs hk hr hq hz]

lemma unit_direction (z : U → ℝ) :
    ∃ u : U → ℝ, vnorm u ≤ 1 ∧ z = vnorm z • u := by
  rcases (vnorm_nn z).eq_or_lt with hz|hz
  · have he := dot_eq_zero.mp (show z ⬝ᵥ z = 0 by rw [← vnorm_sq,← hz]; norm_num)
    exact ⟨z,by linarith,by rw [← hz,zero_smul,he]⟩
  refine ⟨(vnorm z)⁻¹ • z,?_,?_⟩
  · rw [vnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hz.ne']
  rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul]

theorem Controlled.variance (h : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) (z : U → ℝ) :
    μ.E (fun x => ‖(f x - cmean μ f) ⬝ᵥ lift z‖^2) ≤ error K ^ 2 * vnorm z ^ 2 := by
  obtain ⟨u,hu,he⟩ := unit_direction z
  have hz : lift z = (vnorm z : ℂ) • lift u := by
    conv_lhs => rw [he]
    funext i
    simp [lift]
  simp only [hz,dotProduct_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vnorm_nn _),mul_pow,Law.E_mul_left]
  rw [mul_comm (error K ^ 2)]
  exact mul_le_mul_of_nonneg_left (h.variance_unit hk hr hq hu) (sq_nonneg _)

end LogRank.ScaleProduct
