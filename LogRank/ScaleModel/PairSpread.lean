module
public import LogRank.ScaleModel.Regular

/-! Converting two scalar regularizations and a rank bound into a projection error. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleCuts ScaleTransfer
variable {X U V H Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {v : X → V → ℝ}
  {a b c K C D r R ε δ : ℝ} {L : ℕ}

lemma E_abs_dot {f g : X → V → ℝ} (hf : Bdd μ f 1) :
    |μ.E (fun x => f x ⬝ᵥ g x)| ≤ μ.E (fun x => vnorm (g x)) := by
  refine (μ.abs_E_le _).trans (μ.E_mono fun x hx => ?_)
  exact (dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) (hf x hx))

lemma E_root {f : X → ℝ} (he : 0 ≤ ε) (h : μ.E (fun x => f x ^ 2) ≤ ε^2) :
    μ.E f ≤ ε := by
  nlinarith only [(E_square μ f).trans h,he]

lemma Spread.independent_pair (h : Spread μ u a) (g : Spread μ v b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {A : Matrix Z (U × V) ℝ} (hA : Op A R) :
    μ.E (fun x => μ.E (fun y => vnorm (A *ᵥ prodVec (u y) (v x))^2)) ≤
      a * b * (Fintype.card Z * R^2) := by
  rw [Law.E_comm, mul_comm a b, mul_assoc]
  simp only [← slice_apply]
  calc
    _ ≤ μ.E (fun y => b * hs2 (ScaleModel.slice A (u y))) := μ.E_mono fun _ _ => g.image _
    _ ≤ _ := by
      rw [Law.E_mul_left]
      exact mul_le_mul_of_nonneg_left ((h.slice A).trans
        (mul_le_mul_of_nonneg_left hA.hs_bound ha)) hb

lemma relative_pair (hrel : Relative C L) (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hR : 4 ≤ R) (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : (2+D+1/r+log (2*R/ε))^L ≤ log K)
    (hdU : (Fintype.card U:ℝ) ≤ K^D) (hdV : (Fintype.card V:ℝ) ≤ K^D)
    (hdZ : (Fintype.card Z:ℝ) ≤ K^D)
    (hu : Bdd μ u 1) (hv : Bdd μ v 1) (hs : Scalar μ K r u)
    (h : Spread μ u a) (g : Spread μ v b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A : Matrix Z (U × V) ℝ} (hA : Op A R) (hd : 0 ≤ δ)
    (hsmall : (multiplier C D r)^2 * (a * b * (Fintype.card Z * R^2)) + ε^2 ≤ δ^2) :
    μ.E (fun x => vnorm (A *ᵥ prodVec (u x) (v x))) ≤ δ := by
  apply E_root hd
  exact (hrel hK hD hR hr hr' he he' hl hdU hdV hdZ μ u v A hA.bound
    (fun x hx => ⟨hu x hx,hv x hx⟩) hs).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left
      (h.independent_pair g ha hb hA) (sq_nonneg _)) _).trans hsmall)

/-- A reusable estimate on a centered low group and a diffuse high field. -/
def PairError (μ : Law X) (u : X → U → ℝ) (V Z : Type) [Fintype V] [Fintype Z]
    (t R δ : ℝ) : Prop :=
  ∀ v : X → V → ℝ, Bdd μ v 1 → Spread μ v t⁻¹ →
    ∀ A : Matrix Z (U × V) ℝ, Op A R →
    μ.E (fun x => vnorm (A *ᵥ prodVec (u x - mean μ u) (v x))) ≤ δ

lemma pair_error {t P : ℝ} (hrel : Relative C L) (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hR : 4 ≤ R) (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : (2+D+1/r+log (2*R/ε))^L ≤ log K)
    (hdU : (Fintype.card U:ℝ) ≤ K^D) (hdV : (Fintype.card V:ℝ) ≤ K^D)
    (hdZ : (Fintype.card Z:ℝ) ≤ K^D)
    (hu : Bdd μ u 1) (hs : Scalar μ K r (centered μ u))
    (h : Spread μ (fun x => u x - mean μ u) a) (ha : 0 ≤ a) (ht : 0 < t)
    (hp : 4*P ≤ R) (hd : 0 ≤ δ)
    (hsmall : (multiplier C D r)^2 * (a * t⁻¹ * (Fintype.card Z * R^2)) + ε^2 ≤ δ^2) :
    PairError μ u V Z t P δ := by
  intro v hv g A hA
  have hh := relative_pair hrel hK hD hR hr hr' he he' hl hdU hdV hdZ
    (centered_unit hu) hv hs (centered_spread h ha) g ha (by positivity)
    ((hA.scale (by norm_num : (0:ℝ) ≤ 4)).mono hp) hd hsmall
  have eq (x : X) : (4:ℝ) • prodVec (centered μ u x) (v x) =
      prodVec (u x - mean μ u) (v x) := by
    funext i
    simp only [prodVec, centered, Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [smul_mulVec, ← Matrix.mulVec_smul, eq] using hh

end LogRank.ScaleModel
