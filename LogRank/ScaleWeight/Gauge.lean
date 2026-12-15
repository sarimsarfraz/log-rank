module
public import LogRank.ScaleWeight.Stability

/-! One gauge controls every fixed complement after every permissible change. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

def Controls (μ : Law X) (v : X → V → ℝ) (K b κ : ℝ) (N : Gauge U)
    (C : Matrix (W × Z) (V × U) ℝ) : Prop :=
  ∀ (ν : Law X), Change μ ν (K^(b/2)) → ∀ y, N.adm y → ∀ t, vnorm t ≤ 1 →
    ν.E (fun x => vnorm (restrict C y t *ᵥ v x)) ≤ 9*κ

lemma controls_unit (h : Budget K a b B D R T L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1)
    (hsv : Scalar μ K b v) (hsu : Scalar μ K b u)
    (hσ : 0 ≤ σ) (hsp : Spread μ v σ) (hw : (Fintype.card W:ℝ)*σ ≤ T^2)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hC : Op C R) (he : Op (flatten μ C v u) 1) :
    ∃ N : Gauge U, Cheap μ u K a b R N ∧ Controls μ v K b 1 N C := by
  have ht : Setting (blocks μ C v) K a B D R T L :=
    ⟨h.room,h.a_small,h.one,h.dim,h.size,h.log_le,h.lower,h.upper,hz,hd,h.margin,
      bounded hC hv,basic_square hC hv h.lower,transposed_square hC hσ hsp hw⟩
  obtain ⟨N,hN,hy⟩ := ht.gauge g h.rate hu hsu (mean_square he)
  refine ⟨N,hN,?_⟩
  intro ν hν y ha t ht
  have hh := pow_le_pow_left₀ (vnorm_nn _) (hy y ha t ht) 2
  rw [pack_restrict,norm_pack] at hh
  have hh' := h.stable_square hv hsv hν (restrict_op hC ha.1 ht)
  apply le_of_sq_le_sq _ (by norm_num)
  refine (ScaleModel.E_square ν _).trans ?_
  linarith only [hh,hh']

omit [Fintype W] [Fintype Z] in
lemma flatten_scale (r : ℝ) (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) :
    flatten μ (r • C) v u = r • flatten μ C v u := by
  ext i j
  simp only [flatten,Matrix.smul_apply,of_apply,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma restrict_scale (r : ℝ) (C : Matrix (W × Z) (V × U) ℝ) (y : U → ℝ) (t : Z → ℝ) :
    restrict (r • C) y t = r • restrict C y t := by
  rw [restrict,contract,Matrix.mul_smul,Matrix.smul_mul]
  rfl

lemma Controls.scale {N : Gauge U} (hk : 0 < κ)
    (h : Controls μ v K b 1 N (κ⁻¹ • C)) : Controls μ v K b κ N C := by
  intro ν hν y hy t ht
  have hh := h ν hν y hy t ht
  simp only [restrict_scale,smul_mulVec,vnorm_scale,abs_of_pos (inv_pos.mpr hk),
    Law.E_mul_left,mul_one] at hh
  rwa [inv_mul_eq_div,div_le_iff₀ hk] at hh

theorem controls (h : Budget K a b B D R T L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1)
    (hsv : Scalar μ K b v) (hsu : Scalar μ K b u)
    (hσ : 0 ≤ σ) (hsp : Spread μ v σ) (hw : (Fintype.card W:ℝ)*σ ≤ T^2)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hk : 0 < κ) (hC : Op C (κ*R)) (he : Op (flatten μ C v u) κ) :
    ∃ N : Gauge U, Cheap μ u K a b R N ∧ Controls μ v K b κ N C := by
  have hC' : Op (κ⁻¹ • C) R := by
    simpa only [← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul] using hC.scale (inv_pos.mpr hk).le
  have he' : Op (flatten μ (κ⁻¹ • C) v u) 1 := by
    rw [flatten_scale]
    simpa only [inv_mul_cancel₀ hk.ne'] using he.scale (inv_pos.mpr hk).le
  obtain ⟨N,hN,hc⟩ := controls_unit h g hv hu hsv hsu hσ hsp hw hz hd hC' he'
  exact ⟨N,hN,hc.scale hk⟩

end LogRank.ScaleWeight
