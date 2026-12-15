module
public import LogRank.TangentSpan.Width

/-! Reduced singular vectors give isometric coordinates, with a separate check at scale zero. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

/-- A choice of orthonormal coordinates for the range of a field on a fixed support. -/
structure Storage (μ : Law X) (f : X → V → ℝ) (r : ℝ) where
  space : Type
  [finite : Fintype space]
  A : Matrix V space ℝ
  size : (Fintype.card space:ℝ) ≤ r
  iso : ∀ v, Aᵀ *ᵥ (A *ᵥ v) = v
  recovers : ∀ x, 0 < μ x → A *ᵥ (Aᵀ *ᵥ f x) = f x

attribute [instance] Storage.finite

theorem Width.store (h : Width μ f r) : Nonempty (Storage μ f r) := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  obtain ⟨J,_,_,⟨e⟩⟩ := Bridge.svd A
  refine ⟨⟨J,e.U,?_,fun y => ?_,fun x hx => ?_⟩⟩
  · exact (Nat.cast_le.mpr (e.size.trans A.rank_le_card_width)).trans ha
  · rw [mulVec_mulVec,e.left,one_mulVec]
  have he := (hf x hx).trans (congrArg (fun B : Matrix V I ℝ => B *ᵥ v x) e.split)
  simp only [← mulVec_mulVec] at he
  rw [he,mulVec_mulVec _ e.Uᵀ e.U,e.left,one_mulVec]

def Width.storage (h : Width μ f r) : Storage μ f r := Classical.choice h.store

namespace Storage
variable (t : Storage μ f r)

lemma small : Small t.A := by
  intro v
  rw [mv_dot,t.iso]

lemma norm (v : t.space → ℝ) : vnorm (t.A *ᵥ v) = vnorm v := by
  rw [vnorm,mv_dot,t.iso,vnorm]

def read (x : X) : t.space → ℝ := t.Aᵀ *ᵥ f x

lemma read_norm (x : X) (hx : 0 < μ x) : vnorm (t.read x) = vnorm (f x) := by
  rw [← t.norm,read,t.recovers x hx]

def unitField (a : ℝ) (x : X) : t.space → ℝ := a⁻¹ • t.read x

lemma unit_bound {a : ℝ} (ha : 0 ≤ a) (hf : Bdd μ f a) : Bdd μ (t.unitField a) 1 := by
  intro x hx
  rw [unitField,vnorm_scale,t.read_norm x hx,abs_of_nonneg (inv_nonneg.mpr ha)]
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  exact (mul_le_mul_of_nonneg_left (hf x hx) (inv_nonneg.mpr ha)).trans_eq (inv_mul_cancel₀ h.ne')

lemma decode {a : ℝ} (ha : 0 ≤ a) (hf : Bdd μ f a) (x : X) (hx : 0 < μ x) :
    a • (t.A *ᵥ t.unitField a x) = f x := by
  rcases ha.eq_or_lt with h|h
  · have hz := ScaleModel.vnorm_eq_zero.mp (le_antisymm ((hf x hx).trans h.ge) (vnorm_nn _))
    rw [← h,zero_smul,hz]
  rw [unitField,read,mulVec_smul,t.recovers x hx,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

lemma observe {a : ℝ} (ha : 0 ≤ a) (hf : Bdd μ f a) :
    Observable μ (t.unitField a) a f := by
  refine ⟨a • t.A,?_,fun x hx => ?_⟩
  · simpa only [mul_one] using (Op.of_small t.small).scale ha
  rw [smul_mulVec,t.decode ha hf x hx]

end Storage

end LogRank.TangentSpan
