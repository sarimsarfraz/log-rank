module
public import LogRank.TangentRun.Block

/-! Retracting each new trial to the rows of the original coefficient array. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

variable {n : ℕ} {T : X → Matrix (Mono W n) V ℝ} {Q : Matrix I (Mono W n) ℝ}
    {A : Matrix (X × U) X ℝ} {R : Matrix (U × Mono W n) V ℝ}

lemma projection_small (U : Type) [Fintype U] (hQ : Small Q) :
    Small (Q * (old W U n)ᵀ) :=
  hQ.comp (push_small (Mono.keep_inj U)).transpose

omit [Fintype I] [Fintype V] in
lemma projection_step (s : ℝ) (Q : Matrix I (Mono W n) ℝ) (T : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) :
    Q * (old W U n)ᵀ * TangentFock.step s T R = Q * T := by
  rw [Matrix.mul_assoc,step_pull]

lemma project_gram (hQ : Small Q) (R : Matrix (U × Mono W n) V ℝ) :
    Dom ((onMark U Q * R)ᵀ * (onMark U Q * R)) (Rᵀ * R) := by
  intro v
  rw [quad_gram,quad_gram,← mulVec_mulVec]
  exact mark_small U hQ _

lemma gram_lower (hQ : Small Q) (hs : 0 ≤ s) (T : Matrix (Mono W n) V ℝ) (hr : Short R) :
    Dom (Tᵀ*T + s • ((onMark U Q * R)ᵀ * (onMark U Q * R)))
      ((TangentFock.step s T R)ᵀ * TangentFock.step s T R) := by
  rw [step_gram hs T hr]
  exact (Dom.refl _).plus ((project_gram hQ R).scale hs)

lemma projection_error (hQ : Small Q) (hs : Supported ρ A)
    (he : ∀ t, 0 < ρ t → Q * T t = F t) (x : X) (R : Matrix (U × Mono W n) V ℝ) :
    fnorm (onMark U Q * R - forward A F x) ≤ fnorm (forward A T x - R) := by
  have ht : onMark U Q * forward A T x = forward A F x := by
    rw [← forward_left]
    exact hs.forward_eq he x
  rw [← ht,← Matrix.mul_sub,← fnorm_neg,← Matrix.mul_neg,neg_sub]
  exact fnorm_small_left (mark_small U hQ) _

end LogRank.TangentRun
