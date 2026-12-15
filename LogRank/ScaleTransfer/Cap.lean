module

public import LogRank.ScaleTransfer.LocalPolar

/-! From the real cap to a complex estimate on the first perpendicular subspace. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ i, W i)} {A : I → Matrix (∀ i, W i) H ℝ}
  {Y : Gauge G} {F a b : ℝ} {p : H → ℝ} {q : G → ℝ}
  {x : H → ℂ} {y : G → ℂ} {Z : H × G → ℝ}

def gap : ℝ := 10^30

lemma gap_large : 4 ≤ gap := by norm_num [gap]

lemma gap_pos : 0 < gap := by norm_num [gap]

def Cap (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (Y : Gauge G) (F : ℝ) (Z : H × G → ℝ) : Prop :=
  ∀ u v, vnorm u ≤ 1 → firstTests N A u 1 → Y.adm v →
    |prodVec u v ⬝ᵥ Z| ≤ 2*F/gap

lemma adm_scale (ha : 0 < a) {v : G → ℝ}
    (hv : vnorm v ≤ a) (hY : ∀ j, vnorm (Y.B j *ᵥ v) ≤ a) :
    Y.adm (a⁻¹ • v) := by
  refine ⟨?_,fun j => ?_⟩
  · rwa [vnorm_scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one]
  rw [mulVec_smul,vnorm_scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one]
  exact hY _

lemma first_scale (ha : 0 < a) {u : H → ℝ} (h : firstTests N A u a) :
    firstTests N A (a⁻¹ • u) 1 := by
  intro i
  rw [mulVec_smul,lift_smul]
  refine ((h i).scale _).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']

omit [Fintype H] [Fintype G] in
lemma prodVec_scale (r t : ℝ) (u : H → ℝ) (v : G → ℝ) :
    prodVec (r • u) (t • v) = (r*t) • prodVec u v := by
  funext i
  simp only [prodVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma Cap.bound (h : Cap N A Y F Z) (ha : 0 < a) (hb : 0 < b)
    {u : H → ℝ} {v : G → ℝ} (hu : vnorm u ≤ a) (hv : vnorm v ≤ b)
    (h₁ : firstTests N A u a) (h₂ : ∀ j, vnorm (Y.B j *ᵥ v) ≤ b) :
    ‖pair (lift u) (lift v) ⬝ᵥ lift Z‖ ≤ (a*b) * (2*F/gap) := by
  have hu' : vnorm (a⁻¹ • u) ≤ 1 := by
    rwa [vnorm_scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one]
  have hh := h _ _ hu' (first_scale ha h₁) (adm_scale hb hv h₂)
  rw [prodVec_scale,smul_dotProduct,smul_eq_mul,← mul_inv,abs_mul,
    abs_of_pos (by positivity : 0 < (a*b)⁻¹),inv_mul_le_iff₀ (by positivity)] at hh
  rwa [← lift_pair,dot_lift,Complex.norm_real,Real.norm_eq_abs]

omit [Fintype H] [Fintype G] in
lemma pair_parts_left (x : H → ℂ) (y : G → ℂ) :
    pair x y = pair (lift (reVec x)) y + Complex.I • pair (lift (imVec x)) y := by
  funext i
  have he := congrFun (lift_parts x) i.1
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  rw [← he]
  ring

omit [Fintype H] [Fintype G] in
lemma pair_parts_right (x : H → ℂ) (y : G → ℂ) :
    pair x y = pair x (lift (reVec y)) + Complex.I • pair x (lift (imVec y)) := by
  funext i
  have he := congrFun (lift_parts y) i.2
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  rw [← he]
  ring

lemma parts_bound {a b z : H → ℂ} {r : ℝ}
    (h : ‖a ⬝ᵥ z‖ ≤ r) (h' : ‖b ⬝ᵥ z‖ ≤ r) :
    ‖(a + Complex.I • b) ⬝ᵥ z‖ ≤ 2*r := by
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,two_mul]
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  rwa [norm_mul,Complex.norm_I,one_mul]

lemma Cap.complex (h : Cap N A Y F Z) (ha : 0 < a) (hb : 0 < b)
    (hu : cnorm x ≤ a) (hv : cnorm y ≤ b)
    (h₁ : ∀ i, Tests N (opC (A i) x) a)
    (h₂ : ∀ j, cnorm (opC (Y.B j) y) ≤ b) :
    ‖pair x y ⬝ᵥ lift Z‖ ≤ 2*(2*((a*b) * (2*F/gap))) := by
  have hu' : ∀ u, vnorm u ≤ a → firstTests N A u a →
      ‖pair (lift u) y ⬝ᵥ lift Z‖ ≤ 2*((a*b) * (2*F/gap)) := by
    intro u hu' h₁'
    rw [pair_parts_right]
    exact parts_bound
      (h.bound ha hb hu' ((reVec_norm _).trans hv) h₁'
        (fun j => by rw [← opC_re]; exact (reVec_norm _).trans (h₂ _)))
      (h.bound ha hb hu' ((imVec_norm _).trans hv) h₁'
        (fun j => by rw [← opC_im]; exact (imVec_norm _).trans (h₂ _)))
  rw [pair_parts_left]
  exact parts_bound
    (hu' _ ((reVec_norm _).trans hu) (fun i => by rw [← opC_re]; exact (h₁ i).re))
    (hu' _ ((imVec_norm _).trans hu) (fun i => by rw [← opC_im]; exact (h₁ i).im))

lemma Cap.projected (h : Cap N A Y F Z) (hf : 0 < F)
    (hp : vnorm p = 1) (ht : firstTests N A p (1/F))
    (hu : UnitTests (localSet p F (firstAtoms N A F)) x)
    (hv : UnitTests (localSet q gap (secondAtoms Y)) y) :
    ‖pair (perp p x) y ⬝ᵥ lift Z‖ ≤ 1/(10:ℝ)^16 := by
  have h₁ : cnorm (perp p x) ≤ 4097/F := (hu.perp_bound hp hf).trans
    (div_le_div_of_nonneg_right (by norm_num) hf.le)
  have h₂ : cnorm y ≤ 4096 := hv.base.trans (by norm_num)
  refine (h.complex (by positivity) (by norm_num) h₁ h₂
    (hu.projected hp hf ht) hv.second).trans ?_
  unfold gap
  field_simp
  norm_num

end LogRank.ScaleTransfer.Coord
