module
public import LogRank.TangentFock.Main
public import LogRank.TangentSeed.Main

/-!
# The block metric in orthonormal monomial coordinates
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentFront
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open TangentSeed TangentFock ScaleModel ScaleTransfer ScaleBalance
open Matrix Finset Real
open scoped Classical Matrix Kronecker ComplexOrder

variable {X I V W : Type} [Fintype X] [Fintype I] [Fintype V] [Fintype W]
  {μ : Law X} {n : ℕ} {f : X → Matrix (Mono W n) V ℝ}

omit [Fintype V] in
lemma basis_stack_gram (μ : Law X) (f : X → Matrix (Mono W n) V ℝ) :
    (weightedStack μ (fun x => basis W n * f x))ᵀ *
        weightedStack μ (fun x => basis W n * f x) =
      (weightedStack μ f)ᵀ * weightedStack μ f := by
  rw [weightedStack_gram,weightedStack_gram]
  congr 1
  funext x
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (basis W n)ᵀ,
    basis_gram,Matrix.one_mul]

lemma basis_stack_nuclear (μ : Law X) (f : X → Matrix (Mono W n) V ℝ) (A : Mat V) :
    nuclear (weightedStack μ (fun x => basis W n * f x) * A) =
      nuclear (weightedStack μ f * A) := by
  simpa only [transpose_transpose] using product_eq (basis_stack_gram μ f) Aᵀ

variable [DecidableEq V] {s : I → V → ℝ} {μ₀ : Law I}
    {P : Mat (V × V)} {H M η κ ζ : ℝ}

/-- Prepare the metric before any field is moved to the enlarged variables. -/
theorem prepare (hn : 1 ≤ n) (hr : Relative μ₀ s M η)
    (htr : (second μ₀ s).trace ≤ 4)
    (hh : 1 ≤ H) (hf : ∀ x, 0 < μ x → fnorm (f x) ≤ H)
    (hl : 1/2 ≤ nuclear (weightedStack μ f * root (second_psd μ₀ s)))
    (he : H^2 * η ≤ residualGain n M * (1/2)^2)
    (hp : Pᵀ = P) (hd : fnorm (doubleSample μ₀ s) ≤ 9)
    (hk : fnorm (doubleSample μ₀ s - doubleSample μ₀ s * P) ≤ κ)
    (hz : ∀ x, 0 < μ x → fnorm (bad P (f x)) ≤ ζ)
    (hb : 9*ζ + productBound n * H^2 * κ ≤ residualGain n M * (1/2)^2) :
    ∃ p A Ω, Metric (weightedStack μ f) (second_psd μ₀ s) p A Ω ∧
      residualGain n M ^ 2/4 < μ.E (fun x => fnorm (center μ (fun t => f t*A) x)^2) := by
  have hs : ∀ x, 0 < μ x → ScaleAlgebra.Symmetric (basis W n * f x) :=
    fun x _ => basis_symmetric (f x)
  have hh' : ∀ x, 0 < μ x → fnorm (basis W n * f x) ≤ H :=
    fun x hx => (basis_norm _).trans_le (hf x hx)
  have hl' : 1/2 ≤ TangentResidual.pairing μ₀ s μ (fun x => basis W n * f x) := by
    rw [TangentResidual.pairing,basis_stack_nuclear]
    exact hl
  have hz' : ∀ x, 0 < μ x → fnorm (square (basis W n * f x) * P) ≤ ζ := by
    intro x hx
    rw [square_basis,Matrix.mul_assoc,basis_norm]
    exact hz x hx
  obtain ⟨p,A,Ω,h,hv⟩ := TangentSeed.prepare hn hr htr hs hh hh' hl' he hp hd hk hz' hb
  have hdom := h.dom
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc
    (weightedStack μ (fun x => basis W n * f x))ᵀ,basis_stack_gram,
    Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,← transpose_mul] at hdom
  refine ⟨p,A,Ω,⟨h.lower,?_,?_,h.bounded,hdom,h.exactness⟩,?_⟩
  · rw [← basis_stack_nuclear]
    exact h.first
  · rw [← basis_stack_nuclear]
    exact h.second
  simpa only [center,Matrix.mul_assoc,mul_matMean,← Matrix.mul_sub,basis_norm] using hv

end LogRank.TangentFront

