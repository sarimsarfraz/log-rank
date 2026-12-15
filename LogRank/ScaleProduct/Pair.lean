module

public import LogRank.ScaleProduct.Control

/-!
# Replacing a single factor against an arbitrary bounded complement
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X U V Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  {μ : Law X} {K q : ℝ} {f : X → U → ℂ}

/-- Contract a real test with its first complex factor only. -/
def response (t : U × V → ℝ) (u : U → ℂ) : V → ℂ :=
  fun j => u ⬝ᵥ lift (fun i => t (i,j))

lemma test_pair (t : U × V → ℝ) (u : U → ℂ) (v : V → ℂ) :
    productPair u v ⬝ᵥ lift t = response t u ⬝ᵥ v := by
  simp only [response,productPair,dotProduct,lift,Fintype.sum_prod_type,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma test_sq (t : U × V → ℝ) :
    ∑ j, vnorm (fun i => t (i,j))^2 = vnorm t ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]

lemma norm_reindex (e : U ≃ V) (t : V → ℝ) : vnorm (t ∘ e) = vnorm t := by
  unfold vnorm dotProduct
  exact congrArg Real.sqrt (e.sum_comp fun i => t i * t i)

lemma test_reindex (e : U ≃ V) (t : V → ℝ) (u : V → ℂ) :
    u ⬝ᵥ lift t = (u ∘ e) ⬝ᵥ lift (t ∘ e) :=
  (e.sum_comp fun i => u i * (t i : ℂ)).symm

lemma e_square (μ : Law X) (f : X → ℝ) : (μ.E f)^2 ≤ μ.E (fun x => (f x)^2) := by
  have h := μ.E_nonneg fun x => sq_nonneg (μ.E f - f x)
  simp only [sub_sq,Law.E_add,Law.E_sub,Law.E_mul_left,Law.E_const] at h
  linarith only [h]

lemma Controlled.response_sq (hf : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) (t : U × V → ℝ) :
    μ.E (fun x => cnorm (response t (f x - cmean μ f))^2) ≤ error K ^ 2 * vnorm t ^ 2 := by
  simp only [cnorm_sq,response]
  rw [Law.E_sum,← test_sq,Finset.mul_sum]
  exact sum_le_sum fun _ _ => hf.variance hk hr hq _

/-- The complement may be correlated with the first factor. Cauchy-Schwarz
is applied pointwise to the contracted test, before taking the expectation. -/
theorem Controlled.pair (hf : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) {g : X → V → ℂ} (hg : ∀ x, 0 < μ x → cnorm (g x) ≤ 1)
    {t : U × V → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖productPair (f x - cmean μ f) (g x) ⬝ᵥ lift t‖) ≤ error K := by
  calc
    _ ≤ μ.E (fun x => cnorm (response t (f x - cmean μ f))) := by
      refine μ.E_mono fun x hx => ?_
      rw [test_pair]
      exact (cs _ _).trans (mul_le_of_le_one_right (cnorm_nn _) (hg x hx))
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (error_pos hk).le
      refine (e_square _ _).trans ((hf.response_sq hk hr hq t).trans ?_)
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (vnorm_nn _) ht)

theorem Controlled.replace (hf : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) {g : X → V → ℂ} (hg : ∀ x, 0 < μ x → cnorm (g x) ≤ 1)
    (e : U × V ≃ Z) {u v : X → Z → ℂ}
    (he : ∀ x, (u x - v x) ∘ e = productPair (f x - cmean μ f) (g x))
    {t : Z → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖(u x - v x) ⬝ᵥ lift t‖) ≤ error K := by
  have hh := hf.pair hk hr hq hg (t := t ∘ e) (by rw [norm_reindex]; exact ht)
  exact (μ.E_congr (fun x _ => by rw [test_reindex e t,he])).trans_le hh

end LogRank.ScaleProduct
