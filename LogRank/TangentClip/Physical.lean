module
public import LogRank.TangentClip.Gram
public import LogRank.TangentSeed.Main

/-! Lifting a fixed test and the growth estimate to the physical coordinate space. -/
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

variable {M : Matrix (I × V) Y ℝ} {F : X → Matrix I V ℝ} {d : ℝ}

/-- Lift the test chosen by the search from its isometric coordinates to the physical ones. -/
def test (M : Matrix (I × V) Y ℝ) (Z : X → U × Y → ℝ) (x : X) :=
  unroll (onMark U M *ᵥ Z x)

def payoff (M : Matrix (I × V) Y ℝ) (Z : X → U × Y → ℝ) (F : X → Matrix I V ℝ)
    (N : Mat V) (A : Matrix (X × U) X ℝ) (x : X) :=
  ip (test M Z x * N) (forward A F x)

omit [Fintype X] in
lemma test_norm (hi : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v) (Z : X → U × Y → ℝ) (x : X) :
    fnorm (test M Z x) = vnorm (Z x) := by
  rw [test,unroll_norm,mark_norm hi]

lemma test_observable (h : Small M) (Z : X → U × Y → ℝ) (ν : Law X) :
    Observable ν Z 1 (fun x => coords (test M Z x)) := by
  refine ⟨_,(Op.push (Equiv.prodAssoc U I V).symm.injective).on_left
    (Op.of_small (mark_small U h)),fun x _ => ?_⟩
  rw [← mulVec_mulVec,associate]
  rfl

variable (hi : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hs : Supported ρ A)
include hy hs

omit [Fintype V] [Fintype I] in
lemma expanded (x : X) :
    pack (forward A F x) = (2:ℝ) • (onMark U M *ᵥ action A y x) :=
  hs.image hy x

include hi in
lemma forward_norm (x : X) : fnorm (forward A F x) = 2 * vnorm (action A y x) := by
  rw [← packed_norm,expanded hy hs,vnorm_scale,mark_norm hi,abs_of_pos (by norm_num : (0:ℝ) < 2)]

include hi in
lemma pairing_eq (Z : X → U × Y → ℝ) (x : X) :
    ip (test M Z x) (forward A F x) = 2 * (Z x ⬝ᵥ action A y x) := by
  rw [← packed_dot,expanded hy hs,dotProduct_smul,test,pack_unroll,mark_dot hi,smul_eq_mul]

include hi in
lemma mean_sq (hr : rms η (action A y) ≤ 3*p.G₀/2) :
    η.E (fun x => fnorm (forward A F x)^2) ≤ (3*p.G₀)^2 := by
  simp only [forward_norm hi hy hs,mul_pow,Law.E_mul_left,← rms_sq]
  have ht := pow_le_pow_left₀ (rms_nn _ _) hr 2
  linarith only [ht]

lemma right_growth (hm : Small M) {N : Mat V} (hn : Small N) (hr : Shift ρ η d)
    (hg : Growth p η A y) :
    rms η (action A (fun x => coords (F x * N))) ≤
      p.G₀ * rms η (fun x => coords (F x * N)) + 2*p.ε := by
  have hc : Small ((1 : Mat I) ⊗ₖ Nᵀ) := small_kron (Op.one I).small hn.transpose
  apply relative hg hs hr (hc.comp hm)
  intro x hx
  rw [← coords_right,hy x hx,mulVec_smul,mulVec_mulVec]

end LogRank.TangentClip
