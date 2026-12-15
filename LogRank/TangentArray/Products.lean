module
public import LogRank.TangentArray.Jet

/-! A global product error estimate before selecting a grade. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

open TangentAlgebra
variable {F : X → Matrix (Mono W n) V ℝ} {P : Mat (V × V)} {R : Matrix (U × Mono W n) V ℝ}

lemma first_map (P : Mat (V × V)) (Y : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) :
    pack (firstOrder P Y R) =
      onMark U (mix W n P) *ᵥ both (coords Y) (pack R) := by
  funext ⟨u,i⟩
  rw [mark_apply,both_row,at_mark,mulVec_add,mix_apply,mix_apply]
  rfl

omit [Fintype X] in
lemma bad_field (P : Mat (V × V)) (F : X → Matrix (Mono W n) V ℝ) :
    (fun t => coords (bad P (F t))) =
      fun t => mix W n P *ᵥ prodVec (coords (F t)) (coords (F t)) := by
  funext t
  rw [mix_apply]
  rfl

lemma first_error (P : Mat (V × V)) (A : Matrix (X × U) X ℝ) (F : X → Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) (x : X) :
    pack (forward A (fun t => bad P (F t)) x - firstOrder P (F x) R) =
      onMark U (mix W n P) *ᵥ
        (leibniz A (fun t => coords (F t)) (fun t => coords (F t)) x +
          both (coords (F x)) (pack (forward A F x - R))) := by
  rw [pack_sub,first_map,forward_pack,bad_field,act_map,defect,pack_sub,forward_pack,both_sub,
    sub_add_sub_cancel, mulVec_sub]

theorem first_estimate (hp : Small P) (A : Matrix (X × U) X ℝ) (F : X → Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) (x : X) :
    fnorm (forward A (fun t => bad P (F t)) x - firstOrder P (F x) R) ≤
      productBound n * (vnorm (leibniz A (fun t => coords (F t)) (fun t => coords (F t)) x) +
        2 * fnorm (F x) * fnorm (forward A F x - R)) := by
  rw [← packed_norm,first_error]
  apply ((mark_op U (mix_op W n hp)).apply _).trans
  refine mul_le_mul_of_nonneg_left ((vnorm_add _ _).trans (add_le_add_right ?_ _))
    (TangentResidual.productBound_pos n).le
  rw [← coords_norm,← packed_norm]
  exact both_norm _ _

lemma part_le {Z Y : Matrix (U × Mono W n) V ℝ} (j : ℕ) :
    fnorm (part j Z) ≤ fnorm (part j Y) + fnorm (Y-Z) := by
  have h : part j Z = part j Y - part j (Y-Z) := by
    simp [part,TangentFock.slice,Matrix.mul_sub]
  rw [h]
  exact (fnorm_sub _ _).trans (add_le_add_right (slice_le _ _ _) _)

end LogRank.TangentArray
