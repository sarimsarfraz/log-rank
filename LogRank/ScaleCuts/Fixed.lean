module
public import LogRank.ScaleCuts.Precondition
public import LogRank.ScaleBalance.Events

/-! Scalar control of the squared norm for each of the selected pencil tests. -/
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

variable {μ : Law X} {w : X → U → ℝ}

lemma prob_mono_on {P Q : X → Prop} (h : ∀ x, 0 < μ x → P x → Q x) :
    μ.prob P ≤ μ.prob Q := by
  rw [Law.prob_E,Law.prob_E]
  apply μ.E_mono
  intro x hx
  by_cases hp : P x
  · simp [hp,h x hx hp]
  simp [hp]
  split <;> norm_num

lemma test (hA : Bound A R) (hr : 0 < R) (hv : vnorm v ≤ 1)
    (hw : Scalar μ K a w) (hm : (μ.E fun x => pulse A (w x) v ^ 2) ≤ 1) :
    μ.prob (fun x => 4 < pulse A (w x) v) ≤
      2 * exp (-(K^a) * (1/R^2)^2) := by
  let T := right A v
  let P := (1/R^2) • (Tᵀ * T)
  have ht : Op T R := right_op hA hr.le hv
  have hp : Small P := by
    have h := (ht.transpose.comp ht).scale (by positivity : 0 ≤ 1/R^2)
    rw [← sq,one_div,inv_mul_cancel₀ (by positivity)] at h
    simpa only [P,one_div] using h.small
  have he (x) : quad P (w x) = 1/R^2 * pulse A (w x) v ^ 2 := by
    dsimp only [P,T]
    rw [quad_smul,quad_gram,right_mul,pulse,vnorm_sq]
  have hh := hw P hp (1/R^2) (by positivity)
  simp only [he,Law.E_mul_left] at hh
  apply le_trans _ hh
  refine μ.prob_mono fun x hx => ?_
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [← mul_sub]
  exact lt_mul_of_one_lt_right (by positivity) (by nlinarith)

lemma real_of_complex {P : Finset (V → ℝ)}
    (h : ∀ u : U → ℂ, cnorm u ≤ 1 →
      (∀ v ∈ P, cnorm ((A.map Complex.ofReal) *ᵥ
        productPair u (fun j => (v j : ℂ))) ≤ 4) →
      ∀ v : V → ℂ, cnorm ((A.map Complex.ofReal) *ᵥ productPair u v) ≤ M * cnorm v)
    (hu : vnorm u ≤ 1) (hp : ∀ y ∈ P, pulse A u y ≤ 4) (v : V → ℝ) :
    pulse A u v ≤ M * vnorm v := by
  have he (v : V → ℝ) : cnorm ((A.map Complex.ofReal) *ᵥ productPair (lift u) (lift v)) =
      pulse A u v := by
    have hh : productPair (lift u) (lift v) = lift (prodVec u v) := by
      funext i; simp [productPair,prodVec,lift]
    rw [hh,mul_lift,cnorm_lift,pulse]
  rw [← he,← cnorm_lift v]
  exact h _ (by rwa [cnorm_lift]) (fun y hy => (he y).trans_le (hp y hy)) _

lemma finite_tests (h : Cover C L) (hk : 2 ≤ K) (hD : 1 ≤ D)
    (hR : 4 ≤ R) {a' : ℝ} (ha : 0 < a') (ha' : a' ≤ 1)
    (hL : (2+D+1/a'+log (2*R))^L ≤ log K)
    (hu : (Fintype.card U:ℝ) ≤ K^D) (hv : (Fintype.card V:ℝ) ≤ K^D)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hA : Bound A R)
    (hu' : ∀ x, 0 < μ x → vnorm (w x) ≤ 1) (hw : Scalar μ K a w)
    (hm : ∀ v, (μ.E fun x => pulse A (w x) v ^ 2) ≤ vnorm v ^ 2) :
    μ.prob (fun x => ∃ v, multiplier C D a' * vnorm v < pulse A (w x) v) ≤
      exp (K^a') * (2 * exp (-(K^a) * (1/R^2)^2)) := by
  obtain ⟨P,hP,hvP,ht⟩ := h hk hD hR ha ha' hL hu hv hz A hA
  have he (v) (hv : v ∈ P) := test hA (by linarith) (hvP v hv) hw
    ((hm v).trans (by simpa only [one_pow] using pow_le_pow_left₀ (vnorm_nn _) (hvP v hv) 2))
  have hh := ScaleBalance.union_bound μ P (fun v x => 4 < pulse A (w x) v) he
  apply le_trans _ (hh.trans (mul_le_mul_of_nonneg_right hP (by positivity)))
  apply prob_mono_on
  rintro x hx ⟨v,hv⟩
  by_contra! hn
  exact hv.not_ge (real_of_complex ht (hu' x hx) hn v)

end LogRank.ScaleCuts
