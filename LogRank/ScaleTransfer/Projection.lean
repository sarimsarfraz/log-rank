module

public import LogRank.ScaleTransfer.GaugeValue

/-!
# Euclidean projection onto a finite gauge ball

The variational inequality is proved for any convex feasible set.
We also use it later for minimum-norm lifts selected from nested
subsets of the first input ball.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {G : Type} [Fintype G] {Y : Gauge G} {x y z : G → ℝ} {r s : ℝ}

lemma continuous_vnorm : Continuous (vnorm (V := G)) := by
  unfold vnorm dotProduct
  fun_prop

lemma coord_vnorm (x : G → ℝ) (i : G) : ‖x i‖ ≤ vnorm x := by
  simpa only [cnorm_lift,lift,Complex.norm_real] using cnorm_coord (lift x) i

lemma compact_vball (G : Type) [Fintype G] (hr : 0 ≤ r) :
    IsCompact {x : G → ℝ | vnorm x ≤ r} := by
  apply (isCompact_closedBall (0 : G → ℝ) r).of_isClosed_subset
    (isClosed_le continuous_vnorm continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => (coord_vnorm _ i).trans hx

lemma vnorm_mix (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) :
    vnorm (r • x + s • y) ≤ r+s := by
  refine (vnorm_add _ _).trans ?_
  rw [vnorm_scale,vnorm_scale,abs_of_nonneg hr,abs_of_nonneg hs]
  exact add_le_add (mul_le_of_le_one_right hr hx) (mul_le_of_le_one_right hs hy)

lemma compact_adm (Y : Gauge G) : IsCompact {x | Y.adm x} := by
  have he : {x | Y.adm x} = {x | vnorm x ≤ 1} ∩
      ⋂ j, {x | vnorm (Y.B j *ᵥ x) ≤ 1} := by
    ext
    simp [Gauge.adm]
  rw [he]
  refine (compact_vball _ zero_le_one).inter_right (isClosed_iInter fun j =>
    isClosed_le (continuous_vnorm.comp ?_) continuous_const)
  unfold mulVec dotProduct
  fun_prop

lemma convex_adm (Y : Gauge G) : Convex ℝ {x | Y.adm x} := by
  intro x hx y hy a b ha hb he
  refine ⟨(vnorm_mix ha hb hx.1 hy.1).trans_eq he,fun j => ?_⟩
  rw [mulVec_add,mulVec_smul,mulVec_smul]
  exact (vnorm_mix ha hb (hx.2 j) (hy.2 j)).trans_eq he

lemma zero_adm (Y : Gauge G) : Y.adm 0 := by
  rw [adm_iff,value_zero]
  exact zero_le_one

lemma minimizer_inner {D : Set (G → ℝ)} (hD : Convex ℝ D)
    (hx : x ∈ D) (hy : y ∈ D)
    (h : ∀ u ∈ D, vnorm (z-x)^2 ≤ vnorm (z-u)^2) :
    (z-x) ⬝ᵥ (y-x) ≤ 0 := by
  by_contra! hp
  let e := (z-x) ⬝ᵥ (y-x)
  let t := e/(vnorm (y-x)^2+e)
  have he : 0 < e := hp
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have hh := h _ (hD hx hy (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _))
  rw [show z - ((1-t) • x + t • y) = (z-x) - t • (y-x) by module,
    vnorm_sub_sq (z-x),dotProduct_smul,smul_eq_mul,vnorm_scale,abs_of_pos ht] at hh
  have ht'' : t*(vnorm (y-x)^2+e) = e := div_mul_cancel₀ _ (by positivity)
  have hte : t*vnorm (y-x)^2 < e := by nlinarith only [ht'',ht,he]
  have hf := mul_lt_mul_of_pos_left hte ht
  unfold e at hf
  nlinarith only [hf,hh,mul_pos ht hp]

lemma projection_exists (Y : Gauge G) (z : G → ℝ) :
    ∃ x, Y.adm x ∧ ∀ u, Y.adm u → (z-x) ⬝ᵥ (u-x) ≤ 0 := by
  obtain ⟨x,hx,h⟩ := (compact_adm Y).exists_isMinOn ⟨_,zero_adm Y⟩
    (f := fun u => vnorm (z-u)^2)
    ((continuous_vnorm.comp (continuous_const.sub continuous_id)).pow 2).continuousOn
  exact ⟨x,hx,fun u hu => minimizer_inner (convex_adm Y) hx hu (fun _ hh => h hh)⟩

def project (Y : Gauge G) (z : G → ℝ) := (projection_exists Y z).choose

lemma project_adm (Y : Gauge G) (z : G → ℝ) : Y.adm (project Y z) :=
  (projection_exists Y z).choose_spec.1

lemma project_inner (z : G → ℝ) (hy : Y.adm y) :
    (z-project Y z) ⬝ᵥ (y-project Y z) ≤ 0 :=
  (projection_exists Y z).choose_spec.2 y hy

end LogRank.ScaleTransfer.Coord
