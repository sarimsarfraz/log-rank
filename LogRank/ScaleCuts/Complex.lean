module
public import LogRank.ScaleCuts.Pencils
public import LogRank.ScaleModel.Operator
public import LogRank.ScaleTransfer.Complex

/-! Extending a real pencil cover to complex inputs on both sides. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

lemma part_bounds (w : U → ℂ) :
    vnorm (fun i => (w i).re) ≤ cnorm w ∧ vnorm (fun i => (w i).im) ≤ cnorm w := by
  constructor
  · apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_parts]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_parts]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma real_test {w : U → ℂ} {B : ℝ}
    (h : cnorm ((A.map Complex.ofReal) *ᵥ productPair w (lift v)) ≤ B) :
    vnorm (A *ᵥ prodVec (fun i => (w i).re) v) ≤ B ∧
    vnorm (A *ᵥ prodVec (fun i => (w i).im) v) ≤ B := by
  have hp := part_bounds ((A.map Complex.ofReal) *ᵥ productPair w (lift v))
  rw [mul_re,mul_im] at hp
  simp only [productPair,lift,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add] at hp
  exact ⟨hp.1.trans h,hp.2.trans h⟩

lemma pass_right (hm : 0 ≤ M)
    (h : ∀ v, vnorm (A *ᵥ prodVec u v) ≤ M * vnorm v) (w : V → ℂ) :
    cnorm ((A.map Complex.ofReal) *ᵥ productPair (lift u) w) ≤ M * cnorm w := by
  apply le_of_sq_le_sq _ (mul_nonneg hm (cnorm_nn _))
  rw [mul_pow,cnorm_parts,cnorm_parts,mul_re,mul_im,mul_add]
  simp only [productPair,lift,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  simp only [← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (vnorm_nn _) (h fun i => (w i).re) 2)
    (pow_le_pow_left₀ (vnorm_nn _) (h fun i => (w i).im) 2)

omit [Fintype U] [Fintype V] in
lemma complex_left (w : U → ℂ) (z : V → ℂ) :
    productPair w z = productPair (lift fun i => (w i).re) z +
      Complex.I • productPair (lift fun i => (w i).im) z := by
  funext i
  simp only [productPair,lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← add_mul,mul_comm Complex.I,Complex.re_add_im]

lemma pass_left {P : Finset (V → ℝ)} (hm : 0 ≤ M)
    (h : ∀ u : U → ℝ, vnorm u ≤ 1 →
      (∀ v ∈ P, vnorm (A *ᵥ prodVec u v) ≤ 4) →
      ∀ v, vnorm (A *ᵥ prodVec u v) ≤ M * vnorm v)
    (w : U → ℂ) (hw : cnorm w ≤ 1)
    (hp : ∀ v ∈ P, cnorm ((A.map Complex.ofReal) *ᵥ productPair w (lift v)) ≤ 4)
    (z : V → ℂ) :
    cnorm ((A.map Complex.ofReal) *ᵥ productPair w z) ≤ 2*M * cnorm z := by
  have h₁ := pass_right hm (h _ ((part_bounds w).1.trans hw)
    (fun v hv => (real_test (hp v hv)).1)) z
  have h₂ := pass_right hm (h _ ((part_bounds w).2.trans hw)
    (fun v hv => (real_test (hp v hv)).2)) z
  rw [complex_left,mulVec_add,mulVec_smul]
  apply (cnorm_add _ _).trans
  rw [cnorm_smul,Complex.norm_I,one_mul]
  linarith only [h₁,h₂]

lemma scale_right (h : ∀ v, vnorm v ≤ 1 → vnorm (A *ᵥ prodVec u v) ≤ M) :
    ∀ v, vnorm (A *ᵥ prodVec u v) ≤ M * vnorm v := by
  intro v
  rcases (vnorm_nn v).eq_or_lt with he|he
  · have hv := ScaleModel.vnorm_eq_zero.mp he.symm
    subst v
    simp [show prodVec u (0 : V → ℝ) = 0 by ext; simp [prodVec]]
  have h₁ := h ((vnorm v)⁻¹ • v) (by
    rw [vnorm_scale,abs_of_pos (inv_pos.mpr he),inv_mul_cancel₀ he.ne'])
  have h₂ : prodVec u ((vnorm v)⁻¹ • v) = (vnorm v)⁻¹ • prodVec u v := by
    ext; simp only [prodVec,Pi.smul_apply,smul_eq_mul]; ring
  rw [h₂,mulVec_smul,vnorm_scale,abs_of_pos (inv_pos.mpr he),inv_mul_eq_div,
    div_le_iff₀ he] at h₁
  exact h₁

end LogRank.ScaleCuts
