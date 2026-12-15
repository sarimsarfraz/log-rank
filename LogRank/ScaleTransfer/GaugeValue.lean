module

public import LogRank.ScaleTransfer.ConvexMean

/-! The value of a real gauge, with the identity included as an observation. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G : Type} [Fintype H] [Fintype G] {Y : Gauge H} {R s : ℝ}

def output (Y : Gauge H) : Option Y.J → Type
  | none => H
  | some j => Y.E j

instance (Y : Gauge H) (j : Option Y.J) : Fintype (output Y j) := match j with
  | none => inferInstanceAs (Fintype H)
  | some i => inferInstanceAs (Fintype (Y.E i))

def observe (Y : Gauge H) : ∀ j, Matrix (output Y j) H ℝ
  | none => (1 : Mat H)
  | some j => Y.B j

def gaugeValue (Y : Gauge H) (x : H → ℝ) :=
  univ.sup' univ_nonempty (fun j => vnorm (observe Y j *ᵥ x))

lemma observed_value (Y : Gauge H) (x : H → ℝ) (j : Option Y.J) :
    vnorm (observe Y j *ᵥ x) ≤ gaugeValue Y x :=
  le_sup' (fun j => vnorm (observe Y j *ᵥ x)) (mem_univ _)

lemma value_eq (Y : Gauge H) (x : H → ℝ) :
    ∃ j, gaugeValue Y x = vnorm (observe Y j *ᵥ x) := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun j => vnorm (observe Y j *ᵥ x))
  exact ⟨j,hj⟩

lemma value_le {x : H → ℝ} {a : ℝ}
    (h : ∀ j, vnorm (observe Y j *ᵥ x) ≤ a) : gaugeValue Y x ≤ a :=
  sup'_le _ _ fun j _ => h j

lemma norm_le_value (Y : Gauge H) (x : H → ℝ) : vnorm x ≤ gaugeValue Y x := by
  have h := observed_value Y x none
  change vnorm ((1 : Mat H) *ᵥ x) ≤ _ at h
  rwa [one_mulVec] at h

lemma value_nn (Y : Gauge H) (x : H → ℝ) : 0 ≤ gaugeValue Y x :=
  (vnorm_nn x).trans (norm_le_value _ _)

lemma value_zero (Y : Gauge H) : gaugeValue Y 0 = 0 :=
  le_antisymm (value_le fun j => by rw [mulVec_zero,vnorm_zero]) (value_nn _ _)

lemma value_eq_zero {x : H → ℝ} : gaugeValue Y x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact vnorm_eq_zero.mp (le_antisymm ((norm_le_value _ _).trans_eq h) (vnorm_nn x))
  rintro rfl
  exact value_zero _

lemma adm_iff {x : H → ℝ} : Y.adm x ↔ gaugeValue Y x ≤ 1 := by
  constructor
  · intro h
    apply value_le
    rintro (_|j)
    · change vnorm ((1 : Mat H) *ᵥ x) ≤ 1
      rw [one_mulVec]
      exact h.1
    exact h.2 j
  intro h
  exact ⟨(norm_le_value _ _).trans h,fun j => (observed_value Y x (some j)).trans h⟩

lemma observed_bound (hR : 1 ≤ R) (h : ∀ j, Bound (Y.B j) R) (j : Option Y.J) :
    Bound (observe Y j) R := by
  cases j with
  | none =>
    intro x
    change vnorm ((1 : Mat H) *ᵥ x) ≤ _
    rw [one_mulVec]
    exact le_mul_of_one_le_left (vnorm_nn _) hR
  | some i => exact h i

lemma value_bound (hR : 1 ≤ R) (h : ∀ j, Bound (Y.B j) R) (x : H → ℝ) :
    gaugeValue Y x ≤ R*vnorm x := value_le fun j => observed_bound hR h j x

lemma value_scale (Y : Gauge H) (a : ℝ) (x : H → ℝ) :
    gaugeValue Y (a • x) = |a| * gaugeValue Y x := by
  refine le_antisymm (value_le ?_) ?_
  · intro j
    rw [mulVec_smul,vnorm_scale]
    exact mul_le_mul_of_nonneg_left (observed_value _ _ _) (abs_nonneg _)
  obtain ⟨j,hj⟩ := value_eq Y x
  rw [hj,← vnorm_scale,← mulVec_smul]
  exact observed_value _ _ _

def normalize (Y : Gauge H) (x : H → ℝ) := (gaugeValue Y x)⁻¹ • x

lemma normalize_adm (Y : Gauge H) (x : H → ℝ) : Y.adm (normalize Y x) := by
  rw [adm_iff,normalize,value_scale,abs_of_nonneg (inv_nonneg.mpr (value_nn _ _))]
  by_cases h : gaugeValue Y x = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

lemma normalize_eq (Y : Gauge H) (x : H → ℝ) :
    gaugeValue Y x • normalize Y x = x := by
  by_cases h : gaugeValue Y x = 0
  · rw [value_eq_zero.mp h,value_zero,zero_smul]
  rw [normalize,smul_smul,mul_inv_cancel₀ h,one_smul]

lemma value_support {z : H → ℝ} (h : ∀ u, Y.adm u → |u ⬝ᵥ z| ≤ s)
    (x : H → ℝ) : |x ⬝ᵥ z| ≤ gaugeValue Y x * s := by
  have hh := mul_le_mul_of_nonneg_left (h _ (normalize_adm Y x)) (value_nn Y x)
  have he : |x ⬝ᵥ z| = gaugeValue Y x * |normalize Y x ⬝ᵥ z| := by
    conv_lhs => rw [← normalize_eq Y x]
    rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_nonneg (value_nn _ _)]
  exact he.le.trans hh

lemma bound_tr {B : Matrix G H ℝ} (h : Bound B R) (hr : 0 ≤ R) : Bound Bᵀ R := by
  intro x
  apply real_dual_bound (mul_nonneg hr (vnorm_nn _))
  intro y hy
  rw [dotProduct_comm,← mv_dot,dotProduct_comm]
  exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_right
    ((h _).trans (mul_le_of_le_one_right hr hy)) (vnorm_nn _))

end LogRank.ScaleTransfer.Coord
