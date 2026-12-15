module
public import LogRank.ScaleCuts.Slot

/-! The independent product covariance is invariant on average when a slot is frozen. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

omit [∀ i, Fintype (U i)] in
lemma freeze_average (μ : Law X) (u : X → ∀ i, U i → ℝ) (j : I) :
    ∑ y, μ y • independent μ (frozen u j y) = independent μ u := by
  ext s t
  let f (i : I) (y : X) := u y i (s i) * u y i (t i)
  let c := ∏ i ∈ univ.erase j, μ.E (f i)
  have h (y) : independent μ (frozen u j y) s t = f j y * c := by
    rw [independent,of_apply,← mul_prod_erase univ _ (mem_univ j)]
    simp only [frozen,ite_true,Law.E_const]
    refine congrArg (f j y * ·) (prod_congr rfl fun i hi => ?_)
    simp only [ite_eq_right (mem_erase.mp hi).1,f]
  simp only [Matrix.sum_apply,Matrix.smul_apply,h,smul_eq_mul]
  change μ.E (fun y => f j y*c) = _
  rw [Law.E_mul_right]
  exact mul_prod_erase univ (fun i => μ.E (f i)) (mem_univ j)

lemma freeze_trace (μ : Law X) (u : X → ∀ i, U i → ℝ) (j : I) (A : Mat (∀ i, U i)) :
    (μ.E fun y => (A * independent μ (frozen u j y)).trace) =
      (A * independent μ u).trace := by
  conv_rhs => rw [← freeze_average μ u j]
  simp only [Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,Law.E]

omit [∀ i, Fintype (U i)] in
lemma frozen_done (h : ∀ i x y, u x i = u y i) (μ : Law X) :
    second μ (fun x => product (u x)) = independent μ u := by
  obtain ⟨z,_⟩ := μ.exists_pos
  have h₀ (x) : u x = u z := funext fun i => h i x z
  ext s t
  have he (i : I) : (μ.E fun x => u x i (s i) * u x i (t i)) = u z i (s i) * u z i (t i) := by
    exact (μ.E_congr fun x _ => by rw [h₀ x]).trans (μ.E_const _)
  rw [second,independent,of_apply]
  simp only [he,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,projector,vecMulVec_apply]
  change (μ.E fun x => product (u x) s * product (u x) t) = _
  rw [show (μ.E fun x => product (u x) s * product (u x) t) =
    product (u z) s * product (u z) t from
    (μ.E_congr fun x _ => by rw [h₀ x]).trans (μ.E_const _)]
  rw [prod_mul_distrib]
  rfl

lemma independent_psd (μ : Law X) (u : X → ∀ i, U i → ℝ) :
    (independent μ u).PosSemidef := by
  rw [ScaleModel.independent_eq]
  exact ScaleModel.tensorMap_psd (fun i => second_psd _ _)

lemma energy (μ : Law X) (u : X → ∀ i, U i → ℝ) (A : Mat (∀ i, U i)) :
    (μ.E fun x => vnorm (A *ᵥ product (u x))^2) =
      (Aᵀ * A * second μ (fun x => product (u x))).trace := by
  rw [← trace_second]
  simp only [quad_gram,vnorm_sq]

end LogRank.ScaleCuts
