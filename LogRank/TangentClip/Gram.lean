module
public import LogRank.TangentArray.Main

/-! Testing an arbitrary physical contraction with the given program. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentClip
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget TangentPoint ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype I]
    [Fintype J] [Fintype Y] {μ ν ρ η : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ}
    {A : Matrix (X × U) X ℝ} {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' : ℕ}

/-- A contraction into an arbitrarily large space can be tested in the source dimension. -/
lemma square_root {M : Matrix I Y ℝ} (hM : Small M) :
    ∃ N : Mat Y, Small N ∧ ∀ v, vnorm (N *ᵥ v) = vnorm (M *ᵥ v) := by
  let N := root (gram_psd M)
  have he (v : Y → ℝ) : (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    unfold N
    rw [← quad_gram,← quad_gram,root_gram]
  exact ⟨N,fun v => (he v).trans_le (hM v),fun v => by rw [vnorm,he,vnorm]⟩

lemma per_mark {M : Matrix I Y ℝ} {N : Matrix J Y ℝ}
    (he : ∀ v, vnorm (N *ᵥ v) = vnorm (M *ᵥ v)) (w : U × Y → ℝ) :
    vnorm (onMark U N *ᵥ w) = vnorm (onMark U M *ᵥ w) := by
  apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
  rw [norm_fibres,norm_fibres]
  apply sum_congr rfl
  intro u _
  rw [mark_row,mark_row,he]

lemma rectangular (h : Growth p η A y) {M : Matrix I Y ℝ} (hm : Small M) :
    rms η (action A (fun t => M *ᵥ y t)) ≤ p.G₀ * rms η (fun t => M *ᵥ y t) + p.ε := by
  obtain ⟨N,hn,he⟩ := square_root hm
  have hh := h N hn
  simpa only [rms,act_map,per_mark he,he] using hh

lemma rms_on {f : X → I → ℝ} {g : X → J → ℝ}
    (h : ∀ x, 0 < η x → vnorm (f x) = vnorm (g x)) : rms η f = rms η g := by
  exact congrArg Real.sqrt (η.E_congr (fun x hx => congrArg (· ^ 2) (h x hx)))

/-- The image identity is required only where the old law is positive. -/
lemma relative (h : Growth p η A y) (hs : Supported ρ A) {c : ℝ} (hr : Shift ρ η c)
    {f : X → I → ℝ} {M : Matrix I Y ℝ} (hm : Small M)
    (he : ∀ x, 0 < ρ x → f x = (2:ℝ) • (M *ᵥ y x)) :
    rms η (action A f) ≤ p.G₀ * rms η f + 2*p.ε := by
  let g := fun x => M *ᵥ y x
  have h₁ : action A f = fun x => (2:ℝ) • action A g x := by
    rw [hs.congr (g := fun x => (2:ℝ) • g x) he]
    exact funext (act_scale _ _ _)
  have h₂ : rms η f = rms η (fun x => (2:ℝ) • g x) :=
    rms_on fun x hx => congrArg vnorm (he x (hr.support hx))
  rw [h₁,h₂,rms_smul,rms_smul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : rms η (action A g) ≤ p.G₀ * rms η g + p.ε := rectangular h hm
  linarith only [ha]

end LogRank.TangentClip
