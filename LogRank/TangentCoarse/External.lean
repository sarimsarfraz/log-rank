module
public import LogRank.TangentCoarse.Mark
public import LogRank.TangentOptimize.Spec
public import LogRank.TangentArity.Spec

/-!
# Transferring an inverse witness to every later law
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {X U V A B : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ}
    {D : Matrix V U ℝ} {F : Matrix V (A × B) ℝ} {K σ e : ℝ}

lemma external_unit {T : Matrix U (A × B) ℝ}
    (h : ∀ z : A → ℝ, vnorm z ≤ 1 →
      μ.E (fun x => vnorm ((slice T z)ᵀ *ᵥ u x)^2) ≤ e) :
    External μ u T e := by
  intro z
  obtain ⟨w,hw,hz⟩ := unit_direction z
  conv_lhs => rw [hz]
  simp only [slice_smul,transpose_smul,smul_mulVec,vnorm_scale,
    abs_of_nonneg (vnorm_nn _),mul_pow,Law.E_mul_left]
  rw [mul_comm e]
  exact mul_le_mul_of_nonneg_left (h w hw) (sq_nonneg _)

lemma slice_test (F : Matrix V (A × B) ℝ) (z : A → ℝ) (v : V → ℝ) :
    (slice F z)ᵀ *ᵥ v = fun w => ∑ i, z i * (Fᵀ *ᵥ v) (i,w) := by
  funext w
  simp only [mulVec_apply,dotProduct,row,transpose_apply,slice_entry,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma external_map (q : Slack K σ) (hD : Op D 1) (hF : Small F)
    (hd : Fintype.card V ≤ Fintype.card U) (hp : 0 < (Fintype.card V:ℝ))
    (hu : Flat μ u (tiny K σ)) (hv : Flat ν v (tiny K σ))
    (hf : ∀ z : A → ℝ, ν.E (fun x =>
      vnorm (fun w => ∑ i, z i * (Fᵀ *ᵥ v x) (i,w))^2) ≤
        K^(-rate/10^5) * vnorm z^2) :
    External μ u (Dᵀ * F) (3*tiny K σ) := by
  apply external_unit
  intro z hz
  have ht : Op (slice F z) 1 := ((Op.of_small hF).slice z).mono (by rwa [one_mul])
  have hf' : ν.E (fun x => vnorm ((slice F z)ᵀ *ᵥ v x)^2) ≤ tiny K σ := by
    simp only [slice_test]
    have hk := rpow_nonneg q.k0.le (-rate/10^5)
    exact (hf z).trans ((mul_le_of_le_one_right hk (pow_le_one₀ (vnorm_nn _) hz)).trans
      q.external_loss)
  have hE := (abs_le.mp (hv.test ht.transpose)).1
  have he : (slice (Dᵀ * F) z)ᵀ = (slice F z)ᵀ * D := by
    rw [slice,slice,Matrix.mul_assoc,transpose_mul,transpose_transpose]
  rw [he]
  have hI := (abs_le.mp (hu.test (ht.transpose.on_right hD))).2
  have hn : hs2 ((slice F z)ᵀ * D) ≤ hs2 (slice F z)ᵀ := by
    rw [← fnorm_sq,← fnorm_sq]
    exact pow_le_pow_left₀ (fnorm_nn _) (fnorm_small_right hD.small _) _
  have hq := mul_le_mul (one_div_le_one_div_of_le hp (Nat.cast_le.mpr hd)) hn
    (hs2_nn _) (by positivity)
  simp only [one_div] at hq
  linarith only [hf',hE,hI,hq]

lemma witness_pair (hF : Small F)
    {u : U → ℝ} {v : V → ℝ} {x : A → ℝ} {y : B → ℝ} {w η : ℝ}
    (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) (hw : 1/2 ≤ w) (he : 0 ≤ η)
    (hu : vnorm (v - w⁻¹ • (D *ᵥ u)) ≤ η)
    (hv : 3*η ≤ v ⬝ᵥ (F *ᵥ prodVec x y)) :
    η ≤ u ⬝ᵥ ((Dᵀ * F) *ᵥ prodVec x y) := by
  have ht := dot_bound (v - w⁻¹ • (D *ᵥ u)) (F *ᵥ prodVec x y)
  have hn : vnorm (F *ᵥ prodVec x y) ≤ 1 := (vnorm_small hF (prodVec x y)).trans (by
    rw [vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hy).trans hx)
  have hh := (le_abs_self _).trans
    (ht.trans ((mul_le_of_le_one_right (vnorm_nn _) hn).trans hu))
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at hh
  rw [← mulVec_mulVec,mv_dot,transpose_transpose]
  have hp : 0 < w := by linarith
  have h : 2*η ≤ w⁻¹*((D *ᵥ u) ⬝ᵥ (F *ᵥ prodVec x y)) := by linarith only [hv,hh]
  exact le_trans (by nlinarith only [hw,he]) ((le_inv_mul_iff₀ hp).mp h)

end LogRank.TangentCoarse

