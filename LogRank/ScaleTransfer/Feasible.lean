module

public import LogRank.ScaleTransfer.Centers

/-! Geometry and stability of the evolving first-input constraints. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {x x' v : H → ℝ} {y : G → ℝ} {R α δ r s : ℝ}

abbrev Family (G : Type) := Finset (G → ℝ)

def family (l : Family G) : l → G → ℝ := Subtype.val

variable {l l' : Family G}

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma apply_right (C : Matrix (∀ j, W j) (H × G) ℝ) (x : H → ℝ) (y : G → ℝ) :
    C *ᵥ prodVec x y = (C * appendVec y) *ᵥ x := by
  rw [← mulVec_mulVec,appendVec_mul]
  rfl

lemma pass_closed (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (α : ℝ) (y : G → ℝ) :
    IsClosed {x | Pass N C α x y} := by
  have he : {x | Pass N C α x y} = ⋂ (w : ∀ i, W i → ℂ) (_ : N.admC (product w)),
      {x | ‖product w ⬝ᵥ lift ((C * appendVec y) *ᵥ x)‖ ≤ α} := by
    ext x
    simp only [Set.mem_ofPred_eq,Pass,Tests,Set.mem_iInter,apply_right]
  rw [he]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  unfold lift mulVec dotProduct
  fun_prop

lemma Pass.combine (h : Pass N C α x y) (h' : Pass N C α x' y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s = 1) :
    Pass N C α (r • x + s • x') y := by
  rw [Pass,apply_right,mulVec_add,mulVec_smul,mulVec_smul,← apply_right,
    ← apply_right,lift_add,lift_smul,lift_smul]
  refine ((Tests.scale h _).add (Tests.scale h' _)).mono ?_
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hr,abs_of_nonneg hs,← add_mul,he,one_mul]

lemma pass_small (hR : 0 < R) (hC : Bound C R)
    (hx : vnorm x ≤ α/R) (hy : vnorm y ≤ 1) : Pass N C α x y := by
  intro w hw
  refine (cs _ _).trans ((mul_le_of_le_one_left (cnorm_nn _) hw.1).trans ?_)
  rw [cnorm_lift]
  refine (hC _).trans ?_
  rw [vnorm_prod,mul_comm R,← le_div_iff₀ hR]
  exact (mul_le_of_le_one_right (vnorm_nn _) hy).trans hx

lemma pass_near (hR : 0 < R) (hC : Bound C R)
    (h : Pass N C α x' y) (hy : vnorm y ≤ 1) (he : vnorm (x-x') ≤ α/R) :
    Pass N C (2*α) x y := by
  have hs : Tests N (lift (C *ᵥ prodVec (x-x') y)) α := pass_small hR hC he hy
  have hh := hs.add h
  rw [apply_right C (x-x'),mulVec_sub,← apply_right,← apply_right,lift_sub,sub_add_cancel] at hh
  rw [two_mul]
  exact hh

lemma feasible_zero (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (hα : 0 ≤ α) : feasible N C (family l) α 0 := by
  refine ⟨by rw [vnorm_zero]; exact zero_le_one,fun i w _ => ?_⟩
  rw [apply_right,mulVec_zero,lift_zero,dotProduct_zero,norm_zero]
  exact hα

lemma feasible_compact (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (α : ℝ) : IsCompact {x | feasible N C (family l) α x} := by
  have he : {x | feasible N C (family l) α x} =
      {x | vnorm x ≤ 1} ∩ ⋂ i, {x | Pass N C α x (family l i)} := by
    ext
    simp only [feasible,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  exact (compact_vball _ zero_le_one).inter_right (isClosed_iInter fun _ => pass_closed _ _ _ _)

lemma feasible_convex (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (α : ℝ) : Convex ℝ {x | feasible N C (family l) α x} :=
  fun _ hx _ hy _ _ hr hs he =>
    ⟨(vnorm_mix hr hs hx.1 hy.1).trans_eq he,
      fun i => (hx.2 i).combine (hy.2 i) hr hs he⟩

lemma feasible_of_subset (hl : l ⊆ l') (hx : feasible N C (family l') α x) :
    feasible N C (family l) α x :=
  ⟨hx.1,fun i => hx.2 ⟨i,hl i.property⟩⟩

def cell (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :=
  {x | feasible N C (family l) α x ∧ vnorm (slice (x-v) Z) ≤ δ}

lemma cell_compact (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :
    IsCompact (cell N C l Z α δ v) := by
  refine (feasible_compact N C l α).inter_right (t := {x | vnorm (slice (x-v) Z) ≤ δ})
    (isClosed_le (continuous_vnorm.comp ?_) continuous_const)
  unfold slice
  fun_prop

lemma cell_convex (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :
    Convex ℝ (cell N C l Z α δ v) := by
  intro x hx y hy a b ha hb he
  refine ⟨feasible_convex N C l α hx.1 hy.1 ha hb he,?_⟩
  have hv : slice (a • x + b • y - v) Z = a • slice (x-v) Z + b • slice (y-v) Z := by
    have hh : a • x + b • y - v = a • (x-v) + b • (y-v) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
    rw [hh]
    funext j
    simp only [slice,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
  rw [hv]
  refine (vnorm_add _ _).trans ?_
  rw [vnorm_scale,vnorm_scale,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq
    (by rw [← add_mul,he,one_mul])

end LogRank.ScaleTransfer.Coord
