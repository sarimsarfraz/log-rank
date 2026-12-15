module
public import LogRank.TangentArray.Products

/-! Recover bounds for unscaled fields and approximate the action in one smaller subspace. -/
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

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

open TangentPoint

variable {t : Storage μ f r} {a : ℝ}

lemma decoded_action (ht : Supported μ A) (ha : 0 ≤ a) (hf : Bdd μ f a)
    (t : Storage μ f r) (x : X) :
    action A f x = a • (onMark U t.A *ᵥ action A (t.unitField a) x) :=
  ht.image (fun i hi => (t.decode ha hf i hi).symm) x

lemma decoded_defect (ht : Supported μ A) (ha : 0 ≤ a) (hf : Bdd μ f a)
    (t : Storage μ f r) {x : X} (hx : 0 < μ x) :
    vnorm (leibniz A f f x) ≤ vnorm (leibniz A (t.unitField a) (t.unitField a) x) * a^2 := by
  rw [ht.product (fun i hi => (t.decode ha hf i hi).symm) hx,vnorm_scale,
    abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (vnorm_small (mark_small U (small_kron t.small t.small)) _) (sq_nonneg _)

lemma action_bound (ht : Supported μ A) (ha : 0 ≤ a) (hf : Bdd μ f a)
    (h : Approx p K ν A (t.unitField a)) {x : X} (hx : 0 < ν x) :
    vnorm (action A f x) ≤ p.G*a := by
  obtain ⟨_,_,_,_,_,hh⟩ := h
  rw [decoded_action ht ha hf t x,vnorm_scale,abs_of_nonneg ha,mark_norm t.iso,mul_comm]
  exact mul_le_mul_of_nonneg_right (hh x hx).1 ha

lemma project_small [DecidableEq I] {M : Matrix W I ℝ} (h : Mᵀ * M = 1) :
    Small M := by
  intro v
  rw [← quad_gram,h,quad_one]

/-- Expand projected unit coordinates after applying the projection on the smaller space. -/
theorem decode_projection (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
    (ht : Supported μ A) (ha : 0 ≤ a) (ha' : a ≤ p.H) (hf : Bdd μ f a)
    (hr : r ≤ limit K D j) (h : Approx p K ν A (t.unitField a)) :
    ∃ z : X → U × V → ℝ, Width ν z (quota p K D (j+1)) ∧
      ∀ x, 0 < ν x → vnorm (z x) ≤ vnorm (action A f x) ∧
        vnorm (action A f x - z x) ≤ p.ε₁ := by
  obtain ⟨E,_,M,hm,hg,he⟩ := h
  let y x := action A (t.unitField a) x
  let z x := M *ᵥ (Mᵀ *ᵥ y x)
  have hw : Width ν z (quota p K D (j+1)) :=
    ⟨E,inferInstance,M,fun x => Mᵀ *ᵥ y x,quota_le q hk (t.size.trans hr) hm,fun _ _ => rfl⟩
  refine ⟨_,(hw.map (onMark U t.A)).scale a,?_⟩
  intro x hx
  rw [decoded_action ht ha hf t x]
  change vnorm (a • (onMark U t.A *ᵥ z x)) ≤ vnorm (a • (onMark U t.A *ᵥ y x)) ∧
    vnorm (a • (onMark U t.A *ᵥ y x) - a • (onMark U t.A *ᵥ z x)) ≤ p.ε₁
  rw [← smul_sub,← mulVec_sub,vnorm_scale,vnorm_scale,vnorm_scale,
    mark_norm t.iso,mark_norm t.iso,mark_norm t.iso,abs_of_nonneg ha]
  constructor
  · have hs := project_small hg
    exact mul_le_mul_of_nonneg_left ((vnorm_small hs _).trans (vnorm_small hs.transpose _)) ha
  · refine (mul_le_mul ha' (he x hx).2 (vnorm_nn _) q.H_pos.le).trans ?_
    rw [← mul_assoc,mul_comm p.H]
    exact q.compress

end LogRank.TangentArray
