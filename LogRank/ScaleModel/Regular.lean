module
public import LogRank.ScaleModel.HighOrder
public import LogRank.ScaleTransfer.Stability

/-! Concentration of linear images and of centered low variables. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
open scoped ComplexOrder

variable {X U V Z H : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z] [Fintype H]
  {μ : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {K r a c : ℝ}

lemma Shift.change {ν : Law X} (h : Shift μ ν c) : Change μ ν c := h

lemma shift_zero (μ : Law X) (hc : 0 ≤ c) : Change μ μ c := (Shift.refl μ).mono hc

lemma Op.mixed {A : Matrix Z U ℝ} {B : Matrix H V ℝ}
    (ha : Op A 1) (hb : Op B 1) (h : Mixed μ K r u v) :
    Mixed μ K r (fun x => A *ᵥ u x) (fun x => B *ᵥ v x) := by
  intro C hc
  have hh := h (Aᵀ * (C * B)) (ha.transpose.on_left ((Op.of_small hc).on_right hb)).small
  simpa only [← mulVec_mulVec, mv_dot Aᵀ, transpose_transpose] using hh

lemma Op.scalar {A : Matrix Z U ℝ} (ha : Op A 1) (h : Scalar μ K r u) :
    Scalar μ K r (fun x => A *ᵥ u x) := by
  intro C hc
  have hh := h (Aᵀ * C * A) ((ha.transpose.on_left (Op.of_small hc)).on_right ha).small
  simpa only [quad_compress] using hh

lemma scalar_of_mixed (h : Mixed μ K r u u) : Scalar μ K r u := h

lemma tails_linear (hm : Mixed μ K r u (fun _ (_ : Unit) => 1)) {z : U → ℝ}
    (hz : vnorm z ≤ 1) : Tails μ K r (fun x => u x ⬝ᵥ z) := by
  let c : Unit → ℝ := fun _ => 1
  have hc : vnorm c ≤ 1 := by simp [c, vnorm, dotProduct]
  have ht := hm _ ((Op.outer hz hc).mono (by norm_num : (1:ℝ)*1 ≤ 1)).small
  simpa [outer_apply, c, dotProduct] using ht

lemma unit_direction (z : U → ℝ) :
    ∃ y : U → ℝ, vnorm y ≤ 1 ∧ z = vnorm z • y := by
  by_cases hz : vnorm z = 0
  · exact ⟨0, by simp, by simp [vnorm_eq_zero.mp hz]⟩
  have hp := lt_of_le_of_ne (vnorm_nn z) (Ne.symm hz)
  refine ⟨(vnorm z)⁻¹ • z, ?_, ?_⟩
  · rw [vnorm_scale, abs_of_pos (by positivity), inv_mul_cancel₀ hz]
  · rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

lemma spread_unit (h : ∀ z, vnorm z ≤ 1 → μ.E (fun x => (u x ⬝ᵥ z)^2) ≤ a) :
    Spread μ u a := by
  intro z
  obtain ⟨y,hy,he⟩ := unit_direction z
  conv_lhs => rw [he]
  simp only [dotProduct_smul, smul_eq_mul, mul_pow, Law.E_mul_left]
  rw [mul_comm a, ← vnorm_sq]
  exact mul_le_mul_of_nonneg_left (h y hy) (sq_nonneg _)

lemma mean_dot (μ : Law X) (u : X → U → ℝ) (z : U → ℝ) :
    mean μ u ⬝ᵥ z = μ.E (fun x => u x ⬝ᵥ z) := by
  simp only [mean, sum_dotProduct, smul_dotProduct, smul_eq_mul, Law.E]

lemma linear_variance (hK : 2 ≤ K) (hr : 0 < r) (hs : 192/r ≤ log K)
    (hu : Bdd μ u 1) (hm : Mixed μ K r u (fun _ (_ : Unit) => 1)) :
    Spread μ (fun x => u x - mean μ u) (4*K^(-r/3)) := by
  apply spread_unit
  intro z hz
  have h (x : X) (hx : 0 < μ x) : |u x ⬝ᵥ z| ≤ 1 :=
    (dot_bound _ _).trans ((mul_le_of_le_one_right (vnorm_nn _) hz).trans (hu _ hx))
  have ht := (tails_linear hm hz).stable_abs (fun x hx => (h x hx).trans (by norm_num))
    hK hr le_rfl hs (shift_zero μ (by rw [sub_self, Real.rpow_zero]; norm_num))
  have hm' : |mean μ u ⬝ᵥ z| ≤ 1 := (dot_bound _ _).trans
    ((mul_le_of_le_one_right (vnorm_nn _) hz).trans hu.mean)
  calc
    _ ≤ μ.E (fun x => 2*|u x ⬝ᵥ z - mean μ u ⬝ᵥ z|) := by
      apply μ.E_mono
      intro x hx
      rw [sub_dotProduct, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by linarith only [h x hx,hm'])) (abs_nonneg _)
    _ ≤ _ := by rw [Law.E_mul_left, mean_dot]; linarith only [ht]

lemma scalar_centered (hu : Bdd μ u 1) (h : Scalar μ K r (fun x => padVec (u x))) :
    Scalar μ K r (centered μ u) := by
  have hc := direction_op (tailCoord_op U) (scalarCoord_norm U) hu.mean
  have ha := (hc.scale (by norm_num : (0:ℝ) ≤ 1/4)).mono
    (by norm_num : (1/4:ℝ)*4 ≤ 1)
  have hh := ha.scalar h
  simp only [smul_mulVec, direction_apply, tailCoord_apply, scalarCoord_apply, one_smul] at hh
  exact hh


lemma spread_of_pad (hK : 2 ≤ K) (hr : 0 < r) (hs : 192/r ≤ log K) (hu : Bdd μ u 1)
    (hm : Mixed μ K r (fun x => padVec (u x)) (fun _ (_ : Unit) => 1)) :
    Spread μ (fun x => u x - mean μ u) ((4*K^(-r/6))^2) := by
  have hp : Bdd μ (fun x => padVec (u x)) 1 := fun x hx => padVec_unit (hu x hx)
  have h := (linear_variance hK hr hs hp hm).map (by positivity) (tailCoord_op U)
  simp only [Matrix.mulVec_sub, ← mean_matrix, tailCoord_apply] at h
  have hk : 0 < K := by linarith
  rw [mul_pow, ← Real.rpow_mul_natCast hk.le,
    show -r/6 * ((2:ℕ):ℝ) = -r/3 by push_cast; ring]
  convert h using 1
  ring

lemma regularize_centered {D s : ℝ} {L : ℕ} (h : Regularization L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hr : 0 < r) (hrs : r < s) (hs : s ≤ 1)
    (hg : 192/r ≤ log K)
    (hl : (2+log 3+log (2*D)+1/(s-r))^L ≤ log K)
    (hd : (Fintype.card U:ℝ)+1 ≤ K^D)
    (hu : Bdd μ u 1) :
    ∃ ν, Shift μ ν (K^s) ∧ Scalar ν K r (centered ν u) ∧
      Spread ν (fun x => u x - mean ν u) ((4*K^(-r/6))^2) := by
  have hp : Bdd μ (fun x => padVec (u x)) 1 := fun x hx => padVec_unit (hu x hx)
  obtain ⟨ν, hν, hs', _, hm⟩ := h (I := Unit) (V := fun _ => Option U) hK hD hr hrs hs
    (by simpa [show (2:ℝ)+1=3 by norm_num] using hl) (fun _ => by simpa using hd) μ (fun _ x => padVec (u x))
    (fun _ x hx => (hp x hx).trans (by norm_num))
  have hn : Shift μ ν (K^s) := hν
  exact ⟨ν, hn, scalar_centered (hu.shift hn) (hs' ()), spread_of_pad hK hr hg
    (hu.shift hn) (hm ())⟩

end LogRank.ScaleModel
