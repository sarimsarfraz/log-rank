module
public import LogRank.TangentArity.Inspect
public import LogRank.ScaleTransfer.Stability
public import LogRank.TangentShift.Nuclear

/-! Applying scalar regularity to squared norms of linear images. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V Y : Type} [Fintype X] [Fintype V] [Fintype Y] {μ ν : Law X}
  {a : Signal μ V} {k D P α : ℝ} {A : Matrix Y V ℝ}

lemma norm_unit (a : Signal μ V) (x : X) (hx : 0 < μ x) :
    vnorm (a.v x) = 1 := by rw [vnorm,a.unit x hx,sqrt_one]

lemma unit (a : Signal μ V) : Bdd μ a.v 1 :=
  fun x hx => (norm_unit a x hx).le

lemma cap [DecidableEq V] (h : Scalar μ k α a.v) :
    a.ensemble.Cap 2 1 (k^α) := by
  intro F hf t ht
  rw [neg_one_mul]
  refine (μ.prob_mono ?_).trans (h F (effect_norm hf) t ht)
  intro x hx
  exact (lt_sub_iff_add_lt'.mpr hx).trans_le (le_abs_self _)

lemma small_gram (h : Op A 1) : Small (Aᵀ * A) :=
  (h.transpose.on_left h).small

lemma normalize (h : Op A P) (hp : 0 < P) :
    Op (P⁻¹ • A) 1 := (h.scale (inv_pos.mpr hp).le).mono (inv_mul_cancel₀ hp.ne').le

lemma normalize_quad (A : Matrix Y V ℝ) (hp : 0 < P) (v : V → ℝ) :
    vnorm (A *ᵥ v)^2 = P^2 * quad ((P⁻¹ • A)ᵀ * (P⁻¹ • A)) v := by
  rw [quad_gram,smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,vnorm_sq]
  field_simp

lemma stable (hk : 2 ≤ k) (hl : 384 ≤ log k)
    (h : Scalar μ k 1 a.v) (ht : Change μ ν (k^(1/2:ℝ)))
    (hA : Op A P) (hp : 0 < P) :
    ν.E (fun x => vnorm (A *ᵥ a.v x)^2) ≤
      μ.E (fun x => vnorm (A *ᵥ a.v x)^2) + P^2*(2*k^(-(1/6:ℝ))) := by
  have hh := small_gram (normalize hA hp)
  have he := (h _ hh).stable (fun x hx => (TangentShift.bounded_quad hh
    (unit a x hx)).trans (by norm_num : (1:ℝ) ≤ 4)) hk
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by norm_num; exact hl)
    (by rw [show (1:ℝ)-1/2 = 1/2 by ring]; exact ht)
  rw [show (-(1/2)/3:ℝ) = -(1/6) by ring] at he
  simp_rw [normalize_quad A hp,Law.E_mul_left]
  rw [← mul_add,add_comm (μ.E _)]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_trans (le_abs_self _) he))
    (sq_nonneg _)

lemma norm_tail (h : Scalar μ k 1 a.v) (hA : Op A P) (hp : 0 < P)
    {δ : ℝ} (hd : 0 < δ) :
    μ.prob (fun x => μ.E (fun y => vnorm (A *ᵥ a.v y)^2) + δ < vnorm (A *ᵥ a.v x)^2) ≤
      2*exp (-k * (δ/P^2)^2) := by
  have hh := h _ (small_gram (normalize hA hp)) _ (div_pos hd (pow_pos hp 2))
  rw [rpow_one] at hh
  refine (μ.prob_mono ?_).trans hh
  intro x hx
  simp_rw [normalize_quad A hp,Law.E_mul_left] at hx
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  rw [div_lt_iff₀' (pow_pos hp _),mul_sub]
  exact lt_sub_iff_add_lt'.mpr hx

end LogRank.TangentArity.Cut

