module

public import LogRank.ScaleProduct.Growth
public import LogRank.ScaleTransfer.Tensor

/-!
# Linear tests of real and imaginary coordinates
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X U : Type} [Fintype X] [Fintype U] {μ ν : Law X} {K q : ℝ}

def reVec (u : U → ℂ) (i : U) := (u i).re
def imVec (u : U → ℂ) (i : U) := (u i).im

lemma part_bound (u : U → ℂ) :
    vnorm (reVec u) ≤ cnorm u ∧ vnorm (imVec u) ≤ cnorm u := by
  constructor
  · apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_parts]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_parts]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma re_dot (u : U → ℂ) (z : U → ℝ) : (u ⬝ᵥ lift z).re = reVec u ⬝ᵥ z := by
  simp only [dotProduct,lift,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,reVec]

lemma im_dot (u : U → ℂ) (z : U → ℝ) : (u ⬝ᵥ lift z).im = imVec u ⬝ᵥ z := by
  simp only [dotProduct,lift,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,imVec]

omit [Fintype U] in
lemma cmean_sum (μ : Law X) (f : X → U → ℂ) :
    cmean μ f = ∑ x, (μ x : ℂ) • f x := by
  funext i
  simp only [cmean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma cmean_bound {f : X → U → ℂ} (h : ∀ x, 0 < μ x → cnorm (f x) ≤ 1) :
    cnorm (cmean μ f) ≤ 1 := by
  rw [cmean_sum]
  apply (cnorm_sum _ _).trans
  simp only [cnorm_real_smul,abs_of_nonneg (μ.nn _)]
  exact μ.E_le_of_forall_le h

lemma cmean_re (μ : Law X) (f : X → U → ℂ) (z : U → ℝ) :
    reVec (cmean μ f) ⬝ᵥ z = μ.E (fun x => reVec (f x) ⬝ᵥ z) := by
  simp only [← re_dot,cmean_sum,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    Complex.re_sum,Complex.re_ofReal_mul,Law.E]

lemma cmean_im (μ : Law X) (f : X → U → ℂ) (z : U → ℝ) :
    imVec (cmean μ f) ⬝ᵥ z = μ.E (fun x => imVec (f x) ⬝ᵥ z) := by
  simp only [← im_dot,cmean_sum,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    Complex.im_sum,Complex.im_ofReal_mul,Law.E]

omit [Fintype U] in
lemma re_sub (u v : U → ℂ) : reVec (u - v) = reVec u - reVec v := rfl
omit [Fintype U] in
lemma im_sub (u v : U → ℂ) : imVec (u - v) = imVec u - imVec v := rfl

def LinearTests (μ : Law X) (K : ℝ) (f : X → U → ℝ) :=
  Mixed μ K rate f (fun _ (_ : Unit) => 1)

lemma LinearTests.tails {f : X → U → ℝ} (h : LinearTests μ K f)
    {z : U → ℝ} (hz : vnorm z ≤ 1) : Tails μ K rate (fun x => f x ⬝ᵥ z) := by
  let B : Matrix U Unit ℝ := Matrix.of fun i _ => z i
  have he (v : Unit → ℝ) : B *ᵥ v = v () • z := by
    ext i
    simp [B,mulVec,dotProduct,mul_comm]
  have hb : Small B := by
    intro v
    rw [he,dot_scale]
    have hh : z ⬝ᵥ z ≤ 1 := by simpa only [one_pow] using (vnorm_iff (by norm_num)).mp hz
    exact (mul_le_of_le_one_right (sq_nonneg _) hh).trans_eq (by simp [dotProduct,sq])
  have ht := h B hb
  simpa only [he,one_smul] using ht

lemma LinearTests.abs {f : X → U → ℝ} (h : LinearTests μ K f)
    (hf : ∀ x, 0 < μ x → vnorm (f x) ≤ 1)
    (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q) (hc : Change μ ν (K^(base/32)))
    {z : U → ℝ} (hz : vnorm z ≤ 1) :
    ν.E (fun x => |f x ⬝ᵥ z - μ.E (fun y => f y ⬝ᵥ z)|) ≤ 2 * tick K := by
  have hb (x) (hx : 0 < μ x) : |f x ⬝ᵥ z| ≤ 4 :=
    (dot_bound _ _).trans (((mul_le_of_le_one_right (vnorm_nn _) hz).trans (hf x hx)).trans
      (by norm_num))
  exact (h.tails hz).stable_abs hb hk slack_pos slack_le (hr.slack hq)
    (by rw [rate_sub]; exact hc)

lemma vnorm_dual {u : U → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z, vnorm z ≤ 1 → |u ⬝ᵥ z| ≤ r) : vnorm u ≤ r := by
  rcases (vnorm_nn u).eq_or_lt with hu|hu
  · rwa [← hu]
  have ht := h ((vnorm u)⁻¹ • u) (by
    rw [vnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hu.ne'])
  rwa [dotProduct_smul,smul_eq_mul,← vnorm_sq,sq,inv_mul_cancel_left₀ hu.ne',
    abs_of_pos hu] at ht

end LogRank.ScaleProduct
