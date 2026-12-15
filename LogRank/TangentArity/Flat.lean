module
public import LogRank.TangentArity.Hit

/-! Testing the low part against a vector on the first output. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V Z Y W : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype W]
  {μ ν : Law X} {a : Signal μ V} {T : Matrix (Z × Y) V ℝ}
  {k P c r δ : ℝ}

def Flat (a : Signal μ V) (T : Matrix (Z × Y) V ℝ) (c : ℝ) : Prop :=
  ∀ z, μ.E (fun x => vnorm ((block T (a.v x))ᵀ *ᵥ z)^2) ≤ c*(z ⬝ᵥ z)

lemma Flat.image (h : Flat a T c) (D : Matrix W Z ℝ) :
    μ.E (fun x => hs2 (D * block T (a.v x))) ≤ c * hs2 D := by
  have he {M : Matrix W Y ℝ} : hs2 M = ∑ i, M i ⬝ᵥ M i := by simp [hs2,dot_sq]
  have hf (x : X) (i : W) :
      (D * block T (a.v x)) i = (block T (a.v x))ᵀ *ᵥ (D i) := by
    rw [mulVec_transpose]
    rfl
  simp_rw [he,hf,← vnorm_sq]
  rw [Law.E_sum]
  refine (sum_le_sum fun i _ => h (D i)).trans (le_of_eq ?_)
  simp only [← Finset.mul_sum,hs2,dot_sq]

lemma Flat.lift (h : Flat a T c) (D : Matrix W Z ℝ) :
    μ.E (fun x => vnorm (((D ⊗ₖ (1:Mat Y)) * T) *ᵥ a.v x)^2) ≤ c*hs2 D := by
  simpa only [← mulVec_mulVec,vnorm_sq,← asMat_cost,asMat_mul,transpose_one,
    Matrix.mul_one,block] using h.image D

lemma Flat.shift (h : Flat a T c)
    (hk : 2 ≤ k) (hl : 384 ≤ log k) (hc : Scalar μ k 1 a.v)
    (ht : Change μ ν (k^(1/2:ℝ))) (hT : Op T P) (hp : 0 < P)
    {D : Matrix W Z ℝ} (hD : Op D (P^2)) :
    ν.E (fun x => hs2 (D * block T (a.v x))) ≤
      c*hs2 D + P^6*(2*k^(-(1/6:ℝ))) := by
  have hd := ((hD.kron (Op.one Y)).comp hT).mono
    (show P^2*1*P ≤ P^3 by exact le_of_eq (by ring))
  have he := stable hk hl hc ht hd (by positivity)
  have hh := he.trans (add_le_add (h.lift D) le_rfl)
  simpa only [← mulVec_mulVec,vnorm_sq,← asMat_cost,asMat_mul,transpose_one,
    Matrix.mul_one,block,← pow_mul,show 3*2 = 6 by decide] using hh

theorem Flat.independent [DecidableEq Z] (h : Flat a T c)
    (hk : 2 ≤ k) (hl : 384 ≤ log k) (hc : Scalar μ k 1 a.v)
    (ht : Change μ ν (k^(1/2:ℝ))) (hT : Op T P) (hp : 0 < P)
    (hR : RowCap T r) (hr : 0 ≤ r) (hn : 0 ≤ c) (hd : 0 < δ)
    (b : Signal ν Z) (hb : ∀ x, 0 < ν x → Hit T δ (a.v x) (b.v x))
    {v : V → ℝ} (hv : v ⬝ᵥ v = 1) :
    δ^2 * ν.E (fun x => vnorm (inspect T *ᵥ prodVec (b.v x) v)^2) ≤
      c * (r * P^2) + P^6*(2*k^(-(1/6:ℝ))) := by
  have hw : vnorm v ≤ 1 := by rw [vnorm,hv,sqrt_one]
  refine le_trans ?_ ((h.shift hk hl hc ht hT hp (detector_op hT hw)).trans ?_)
  · rw [← Law.E_mul_left]
    refine ν.E_mono fun x hx => ?_
    rw [inspect_act]
    exact (hb x hx).image hd _
  exact add_le_add (mul_le_mul_of_nonneg_left (hR.detector_bound hr hT hv) hn) le_rfl

end LogRank.TangentArity.Cut

