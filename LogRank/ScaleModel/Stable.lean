module
public import LogRank.ScaleModel.Single

/-! Mean stability for all matrix entries of a paired pencil, uniformly over unit vectors. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X U V H Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype H] [Fintype Z]
  {μ ν : Law X} {K a b R W σ t : ℝ}
  {u : X → U → ℝ} {v : X → V → ℝ}

/-- Pointwise unit bounds on the old support normalize an arbitrary mixed test. -/
lemma mixed_stable (h : Mixed μ K a u v) (hu : Bdd μ u 1) (hv : Bdd μ v 1)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Shift μ ν (K^(a-σ))) {A : Matrix U V ℝ} (hA : Op A R) (hR : 0 < R) :
    |ν.E (fun x => u x ⬝ᵥ (A *ᵥ v x)) - μ.E (fun x => u x ⬝ᵥ (A *ᵥ v x))| ≤
      R * (2*K^(-σ/3)) := by
  let B := R⁻¹ • A
  have hb : Op B 1 := (hA.scale (inv_nonneg.mpr hR.le)).mono (by rw [inv_mul_cancel₀ hR.ne'])
  have hh (x : X) (hx : 0 < μ x) : |u x ⬝ᵥ (B *ᵥ v x)| ≤ 4 :=
    (dot_bound _ _).trans ((mul_le_mul (hu x hx) (hb.eval (hv x hx))
      (vnorm_nn _) zero_le_one).trans (by norm_num))
  have ht := (h B hb.small).stable hh hK hσ ha hs hg.change
  simp only [B,smul_mulVec,dotProduct_smul,smul_eq_mul,Law.E_mul_left,← mul_sub,
    abs_mul,abs_of_pos (inv_pos.mpr hR)] at ht
  exact (inv_mul_le_iff₀ hR).mp ht

lemma pair_stable (h : Scalar μ K a u) (hu : Bdd μ u 1)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Shift μ ν (K^(a-σ))) {A F : Matrix Z (U × H) ℝ}
    (hA : Op A R) (hF : Op F R) (hR : 0 < R) {z y : H → ℝ}
    (hz : vnorm z ≤ 1) (hy : vnorm y ≤ 1) :
    |z ⬝ᵥ (averagePair ν (fun x => slice F (u x)) (fun x => slice A (u x)) *ᵥ y) -
      z ⬝ᵥ (averagePair μ (fun x => slice F (u x)) (fun x => slice A (u x)) *ᵥ y)| ≤
      R*R * (2*K^(-σ/3)) := by
  have hh := mixed_stable h hu hu hK hσ ha hs hg
    ((hF.on_right (fixRight_op hz U)).transpose.comp (hA.on_right (fixRight_op hy U)))
    (mul_pos hR hR)
  simpa only [← mulVec_mulVec,mv_dot ((F * fixRight U z)ᵀ),transpose_transpose,
    fixRight_apply,averagePair_test,slice_apply] using hh

variable {p : ℕ} {f : X → U → ℝ} {w y : X → H → ℝ}
  {A F : Coeff p U H Z}

def deviation (μ : Law X) (F A : Coeff p U H Z)
    (u : X → U → ℝ) (h : X → H → ℝ) (x : X) : H → ℝ :=
  (averagePair μ (fun y => atPower F (u y)) (fun y => atPower A (u y)) -
    (atPower F (u x))ᵀ * atPower A (u x)) *ᵥ h x

lemma signedCut_stable (h : Scalar μ K a (fun x => power p (f x))) (hu : Bdd μ f 1)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Shift μ ν (K^(a-σ)))
    (hA : Op (canonical A) R) (hF : Op F R) (hR : 0 < R)
    (hw : Bdd ν w 1) (hy : Bdd ν y 1) :
    ν.E (fun x => w x ⬝ᵥ deviation μ F A f y x) - signedCut ν F A f w y ≤
      R*R * (2*K^(-σ/3)) := by
  rw [signedCut, ← Law.E_sub]
  refine ν.E_le_of_forall_le fun x hx => ?_
  have ht := pair_stable h (hu.power p) hK hσ ha hs hg hA hF hR (hw x hx) (hy x hx)
  have eq (i : X) : slice (canonical A) (power p (f i)) = atPower A (f i) :=
    canonical_power A _
  simp only [eq] at ht
  simp only [deviation,sub_mulVec,dotProduct_sub,sub_sub_sub_cancel_right]
  rw [abs_sub_comm] at ht
  exact (le_abs_self _).trans ht

end LogRank.ScaleModel
