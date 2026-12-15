module
public import LogRank.SongZhang.Hadamard

/-! Finite Gaussian Gram matrices. We use the inverse length squared as parameter. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι]

def gauss (z : X → ι → ℝ) (a : ℝ) : Mat X := Matrix.of fun x y =>
  exp (-(a/2) * ((z x - z y) ⬝ᵥ (z x - z y)))

def env (z : X → ι → ℝ) (a : ℝ) (x : X) : ℝ :=
  exp (-(a/2) * (z x ⬝ᵥ z x))

omit [Fintype X] in
lemma gauss_apply (z : X → ι → ℝ) (a : ℝ) (x y : X) :
    gauss z a x y = exp (-(a/2) * ((z x - z y) ⬝ᵥ (z x - z y))) := rfl

omit [Fintype X] in
lemma gauss_self (z : X → ι → ℝ) (a : ℝ) (x : X) : gauss z a x x = 1 := by
  rw [gauss_apply,sub_self,zero_dotProduct,mul_zero,exp_zero]

omit [Fintype X] in
lemma gauss_shift (z : X → ι → ℝ) (a : ℝ) (v : ι → ℝ) :
    gauss (fun x => z x - v) a = gauss z a := by
  ext x y
  rw [gauss_apply,gauss_apply,sub_sub_sub_cancel_right]

omit [Fintype X] in
lemma gauss_mask (z : X → ι → ℝ) (a : ℝ) :
    gauss z a = mask (env z a) (box (gram z) a) := by
  ext x y
  simp only [gauss_apply,dot_sub_sq,mask_apply,env,box,of_apply,gram_apply,← exp_add]
  congr 1
  ring

lemma gauss_psd (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) : (gauss z a).PosSemidef := by
  rw [gauss_mask]
  exact mask_psd _ (box_psd (psd_gram _) ha)

/-- First and second moments of the Gaussian feature expansion are
available as positive lower bounds in every translated frame. -/
lemma const_linear (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (d : X → ℝ) (v : X → ℝ) :
    (∑ x, (d x * env z a x) * v x)^2 +
      a * ((∑ x, ((d x * env z a x) * v x) • z x) ⬝ᵥ
        (∑ x, ((d x * env z a x) * v x) • z x)) ≤
      quad (mask d (gauss z a)) v := by
  rw [gauss_mask,mask_mask,quad_mask]
  have h := box_bound (psd_gram z) ha {0,1} (fun x => (d x * env z a x) * v x)
  rw [sum_pair (by decide : (0:ℕ) ≠ 1),pwr_zero,pwr_one,quad_plus,quad_smul,quad_smul,
    quad_projector,quad_gram_vec] at h
  simpa only [coeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one,
    Nat.factorial_one,one_mul,dotProduct] using h

def outer (v : ι → ℝ) (ij : ι × ι) : ℝ := v ij.1 * v ij.2

lemma outer_dot (v w : ι → ℝ) : outer v ⬝ᵥ outer w = (v ⬝ᵥ w)^2 := by
  simp only [dotProduct,outer,Fintype.sum_prod_type,sq,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [Fintype X] in
lemma gram_outer (z : X → ι → ℝ) :
    pwr (gram z) 2 = gram (fun x => outer (z x)) := by
  ext x y
  rw [pwr_apply,gram_apply,gram_apply,outer_dot]

lemma second_degree (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (d : X → ℝ) (v : X → ℝ) :
    a^2 / 2 * ((∑ x, ((d x * env z a x) * v x) • outer (z x)) ⬝ᵥ
      (∑ x, ((d x * env z a x) * v x) • outer (z x))) ≤
      quad (mask d (gauss z a)) v := by
  rw [gauss_mask,mask_mask,quad_mask]
  have h := box_single (psd_gram z) ha 2 (fun x => (d x * env z a x) * v x)
  rw [gram_outer,quad_smul,quad_gram_vec] at h
  simpa only [coeff,Nat.factorial_two,Nat.cast_ofNat] using h

def kernel (p : Law X) (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) : State X where
  A := mask (fun x => √(p x)) (gauss z a)
  psd := mask_psd _ (gauss_psd _ ha)
  tr := by
    simp only [trace,diag_apply,mask_apply,gauss_self,mul_one,Real.mul_self_sqrt (p.nn _)]
    exact p.total

lemma kernel_diag (p : Law X) (z : X → ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (x : X) :
    (kernel p z ha).A x x = p x := by
  simp only [kernel,mask_apply,gauss_self,mul_one,Real.mul_self_sqrt (p.nn _)]

end LogRank.SongZhang.Gram
