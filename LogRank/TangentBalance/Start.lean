module

public import LogRank.TangentBalance.Spec
public import LogRank.TangentAlgebra.Stack

/-!
# Initialization in degree zero
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open TangentResidual

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {ν ρ : Law X} {μ : Law Y} {s : Y → V → ℝ} {t : X → V → ℝ}
  {P : Mat (V × V)} {K C : ℝ} {D L : ℕ}

omit [Fintype V] in
lemma initialRow_symmetric (W : Type) (n : ℕ) (v : V → ℝ) :
    Symmetric (initialRow W n v) := fun _ _ _ _ => rfl

omit [Fintype V] in
lemma initialRow_gram (W : Type) [Fintype W] (n : ℕ) (v : V → ℝ) :
    (initialRow W n v)ᵀ * initialRow W n v = projector v := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_sigma,transpose_apply,initialRow,of_apply]
  rw [sum_eq_single (0 : Fin (n+1))]
  · simp only [ite_true,projector,vecMulVec_apply]
    change (∑ _ : Fin 0 → W, v i * v j) = v i * v j
    rw [Fintype.sum_unique]
  · intro d _ hd
    simp [hd]
  · simp

lemma initialRow_norm (W : Type) [Fintype W] (n : ℕ) (v : V → ℝ) :
    fnorm (initialRow W n v) = vnorm v := by
  rw [fnorm,hs2_tr,initialRow_gram,projector,trace_vecMulVec]
  rfl

lemma initialRow_vanish (W : Type) [Fintype W] (n : ℕ) (v : V → ℝ)
    (hp : Pᵀ = P) (hv : P *ᵥ prodVec v v = 0) :
    square (initialRow W n v) * P = 0 := by
  have h : Pᵀ *ᵥ prodVec v v = 0 := by rw [hp,hv]
  have he : (initialRow W n v ⊗ₖ initialRow W n v) * P = 0 := by
    ext ⟨i,j⟩ k
    by_cases hi : i.1 = 0
    · by_cases hj : j.1 = 0
      · simpa only [Matrix.mul_apply,kron_entry,initialRow,of_apply,ite_eq_left hi,ite_eq_left hj,
          mulVec_apply,dotProduct,row_apply,transpose_apply,prodVec,mul_comm,
          Matrix.zero_apply,Pi.zero_apply] using congrFun h k
      simp [Matrix.mul_apply,initialRow,hj]
    simp [Matrix.mul_apply,initialRow,hi]
  rw [square,Matrix.mul_assoc,he,Matrix.mul_zero]

variable [DecidableEq V]

lemma initialRow_pairing (W : Type) [Fintype W] (n : ℕ)
    (μ : Law Y) (s : Y → V → ℝ) (ρ : Law X) (t : X → V → ℝ) :
    pairing μ s ρ (fun x => initialRow W n (t x)) =
      nuclear (sample ρ t * thetaRoot μ s) := by
  have he : (weightedStack ρ (fun x => initialRow W n (t x)))ᵀ *
      weightedStack ρ (fun x => initialRow W n (t x)) = (sample ρ t)ᵀ * sample ρ t := by
    simp only [weightedStack_gram,initialRow_gram,sample_gram,matMean,second]
  simpa only [TangentResidual.pairing,transpose_transpose] using product_eq he (thetaRoot μ s)ᵀ

/-- All degrees above zero vanish, so the starting square is killed
pointwise by the projection. The lower bound holds after regularization. -/
theorem Initial.start (h : Initial μ s ν t P K C D L) (W : Type) [Fintype W] (n : ℕ)
    (hρ : Change ν ρ (K^(1/4:ℝ))) :
    (∀ x, Symmetric (initialRow W n (t x))) ∧
    (∀ x, fnorm (initialRow W n (t x)) ≤ 2) ∧
    (∀ x, square (initialRow W n (t x)) * P = 0) ∧
    1/2 ≤ pairing μ s ρ (fun x => initialRow W n (t x)) :=
  ⟨fun _ => initialRow_symmetric _ _ _,fun x => (initialRow_norm _ _ _).trans_le (h.t_bound x),
    fun x => initialRow_vanish _ _ _ h.symm (h.vanish x),
    (h.lower ρ hρ).trans_eq (initialRow_pairing _ _ μ s ρ t).symm⟩

end LogRank.TangentBalance
