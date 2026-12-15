module
public import LogRank.ScaleModel.JointGap

/-! A perturbation bound in the distinguished residual using only first moments. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {X Z H J : Type} [Fintype X] [Fintype Z] [Fintype H] [Fintype J] [DecidableEq J]
  {μ : Law X} {K : X → Matrix (J → Z) H ℝ} {f : J → TwinField X Z}
  {z r : X → H → ℝ} {x y : X} {B R M : ℝ}

variable {m : ℕ}
  (hf : ∀ j x, 0 < μ x → ∀ y, 0 < μ y → vnorm (f j x y) ≤ B)
  (hK : ∀ x, 0 < μ x → Op (K x) R) (hm : Fintype.card J ≤ m) (hb : 1 ≤ B)

omit [Fintype Z] [Fintype J] in
lemma offSample_support (j k : J) (hx : 0 < μ x) (hy : 0 < μ y) :
    0 < μ (offSample j x y k) := by
  by_cases h : k=j
  · rwa [offSample,h,Function.update_self]
  · rwa [offSample,Function.update_of_ne h]

include hf hK hm hb

lemma sample_bound (hx : 0 < μ x) {v : J → X} (hv : ∀ j, 0 < μ (v j)) (t : H → ℝ) :
    |sampleWord f x v ⬝ᵥ K x *ᵥ t| ≤ B^m * R * vnorm t := by
  have hh : vnorm (sampleWord f x v) ≤ B^m := by
    have hh := product_le (a := fun _ : J => B)
      (v := fun j => f j x (v j)) (fun j => hf j x hx (v j) (hv j))
    rw [prod_const,card_univ] at hh
    exact hh.trans (pow_le_pow_right₀ hb hm)
  rw [mul_assoc]
  exact (dot_bound _ _).trans (mul_le_mul hh ((hK x hx).apply _) (vnorm_nn _)
    (pow_nonneg (zero_le_one.trans hb) _))

lemma gap_error (hz : μ.E (fun x => vnorm (z x)) ≤ M) (hr : 0 ≤ R) (hM : 0 ≤ M) :
    |jointGap μ K z f| ≤ ((1+(m:ℝ))*(B^m*R))*M := by
  let d := B^m*R
  have hd : 0 ≤ d := mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) hr
  have h0 : μ.E (fun x => d * vnorm (z x)) ≤ d*M := by
    rw [Law.E_mul_left]
    exact mul_le_mul_of_nonneg_left hz hd
  have h1 : |μ.E (fun x => sampleWord f x (fun _ => x) ⬝ᵥ K x *ᵥ z x)| ≤ d*M :=
    (μ.abs_E_le _).trans ((μ.E_mono fun x hx =>
      sample_bound hf hK hm hb hx (fun _ => hx) (z x)).trans h0)
  have h2 (j : J) :
      |μ.E (fun y => μ.E fun x =>
        sampleWord f x (offSample j x y) ⬝ᵥ K x *ᵥ z y)| ≤ d*M := by
    refine (μ.abs_E_le _).trans ((μ.E_mono fun y hy => ?_).trans h0)
    exact (μ.abs_E_le _).trans (μ.E_le_of_forall_le fun x hx =>
      sample_bound hf hK hm hb hx (fun k => offSample_support j k hx hy) (z y))
  have h3 := abs_sum_bound (univ : Finset J) (fun j _ => h2 j)
  rw [card_univ] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
    (mul_nonneg hd hM))
  exact (abs_sub _ _).trans ((add_le_add h1 h4).trans (le_of_eq (by unfold d; ring)))

end LogRank.ScaleModel
