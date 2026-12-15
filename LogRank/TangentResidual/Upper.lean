module

public import LogRank.TangentResidual.Energy

/-!
# Averaged coefficient squares against the doubled sample
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

open ScaleModel
variable {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {ν : Law X} {μ : Law Y} {s : Y → V → ℝ} {n : ℕ}
  {f : X → Matrix (Graded W n) V ℝ} {M η H κ ζ : ℝ}

lemma mean_square_error (ν : Law X) (f : X → Matrix (Graded W n) V ℝ)
    (T : Matrix Y (V × V) ℝ) :
    nuclear (matMean ν (fun x => square (f x)) * Tᵀ) ≤
      productBound n * fnorm (weightedStack ν f)^2 * fnorm T := by
  rw [← matMean_mul,weightedStack_fnorm]
  refine (matMean_nuclear _ _).trans ?_
  have he : ν.E (fun x => productBound n * fnorm (f x)^2 * fnorm T) =
      productBound n * ν.E (fun x => fnorm (f x)^2) * fnorm T := by
    rw [← ν.E_mul_left]
    simp only [Law.E,Finset.sum_mul,mul_assoc]
  rw [← he]
  exact ν.E_mono fun x _ => (schatten _ _).trans
    (mul_le_mul_of_nonneg_right (square_fnorm _) (fnorm_nn _))

lemma mean_square_nuclear (ν : Law X) (f : X → Matrix (Graded W n) V ℝ) :
    nuclear (matMean ν (fun x => square (f x))) ≤
      productBound n * nuclear (weightedStack ν f)^2 := by
  refine (matMean_nuclear _ _).trans ?_
  refine (ν.E_mono fun x _ => square_nuclear (f x)).trans ?_
  rw [ν.E_mul_left]
  exact mul_le_mul_of_nonneg_left (stacked_nuclear _ _) (productBound_pos n).le

/-- Remove a small part of the sample in Frobenius norm, then use the
nuclear norm of the stack on both tensor legs of the remainder. -/
theorem square_upper [DecidableEq V] (h : Relative μ s M η) (ν : Law X)
    (f : X → Matrix (Graded W n) V ℝ) :
    nuclear (matMean ν (fun x => square (f x)) * (doubleSample μ s)ᵀ) ≤
      productBound n * √M * pairing μ s ν f ^ 2 +
      productBound n * fnorm (weightedStack ν f)^2 * η := by
  obtain ⟨R,hr,he⟩ := h.whiten
  let D := thetaRoot μ s ⊗ₖ thetaRoot μ s
  let B := matMean ν (fun x => square (f x))
  have ht : B * (doubleSample μ s)ᵀ =
      B * (R*D)ᵀ + B * (doubleSample μ s - R*D)ᵀ := by
    rw [transpose_sub,Matrix.mul_sub,add_sub_cancel]
  change nuclear (B * (doubleSample μ s)ᵀ) ≤ _
  rw [ht]
  refine (ScaleNuclear.triangle _ _).trans (add_le_add ?_ ?_)
  · have hrp : 0 < √M := sqrt_pos.mpr (zero_lt_one.trans_le h.hM)
    have hd : Dᵀ = D := by rw [show D = _ by rfl,kron_trans,thetaRoot_transpose]
    have hb : B * D = matMean ν (fun x => square (f x * thetaRoot μ s)) := by
      simp only [square_mul,matMean_mul]
      rfl
    rw [transpose_mul,hd,← Matrix.mul_assoc,hb]
    refine (op_nuclear_right hr.transpose hrp _).trans ?_
    refine (mul_le_mul_of_nonneg_left (mean_square_nuclear _ _) hrp.le).trans_eq ?_
    rw [weightedStack_mul,pairing,mul_left_comm,mul_assoc]
  exact (mean_square_error _ _ _).trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (productBound_pos _).le (sq_nonneg _)))

theorem centered_upper [DecidableEq V] (h : Relative μ s M η)
    (hf : fnorm (weightedStack ν f) ≤ H) :
    nuclear ((matMean ν (fun x => square (f x)) - square (matMean ν f)) *
      (doubleSample μ s)ᵀ) ≤ productBound n * √M * pairing μ s ν (center ν f)^2 +
        productBound n * H^2 * η := by
  rw [← mean_center_square]
  refine (square_upper h ν (center ν f)).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (fnorm_nn _) ((center_fnorm _ _).trans hf) _)
    (productBound_pos _).le) h.hη

/-- A single test can be fixed independently of the labels and the
degree-bounded arrays. The argument only uses self-adjointness. -/
theorem projected_upper {P : Mat (V × V)} {T : Matrix Y (V × V) ℝ}
    (hf : fnorm (weightedStack ν f) ≤ H)
    (hp : Pᵀ = P) (ht : fnorm T ≤ 9) (hk : fnorm (T - T*P) ≤ κ)
    (hz : ∀ x, 0 < ν x → fnorm (square (f x) * P) ≤ ζ) :
    nuclear (matMean ν (fun x => square (f x)) * Tᵀ) ≤
      9*ζ + productBound n * H^2 * κ := by
  let B := matMean ν (fun x => square (f x))
  have he : B * Tᵀ = B * P * Tᵀ + B * (T - T*P)ᵀ := by
    rw [transpose_sub,transpose_mul,hp,Matrix.mul_sub,← Matrix.mul_assoc,add_sub_cancel]
  change nuclear (B * Tᵀ) ≤ _
  rw [he]
  refine (ScaleNuclear.triangle _ _).trans (add_le_add ?_ ?_)
  · dsimp only [B]
    rw [← matMean_mul,← matMean_mul]
    refine (matMean_nuclear _ _).trans (ν.E_le_of_forall_le fun x hx => ?_)
    rw [mul_comm (9:ℝ)]
    exact (schatten _ _).trans (mul_le_mul (hz x hx) ht (fnorm_nn _)
      ((fnorm_nn _).trans (hz x hx)))
  exact (mean_square_error _ _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fnorm_nn _) hf _) (productBound_pos _).le)
    hk (fnorm_nn _) (mul_nonneg (productBound_pos _).le (sq_nonneg _)))

end LogRank.TangentResidual

