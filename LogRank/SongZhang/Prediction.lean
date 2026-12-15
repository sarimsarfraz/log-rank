module
public import LogRank.SongZhang.Covariance
public import LogRank.SongZhang.Model

/-! The one-step posterior prediction improvement. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {Y ι T Z : Type} [Fintype Y] [Fintype ι] [Fintype T] [Fintype Z]

lemma quad_entries (A : Mat T) (v : T → ℝ) :
    quad A v = ∑ i, ∑ j, v i * A i j * v j := by
  simp only [quad,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

lemma cubic_sq (g : T → ι → ℝ) (c : T → ℝ) :
    ∑ ij, (cubic g c ij) ⬝ᵥ (cubic g c ij) = quad (pwr (gram g) 3) c := by
  simp only [cubic,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    quad_entries,pwr_apply,gram_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = c i * c j * (g j ⬝ᵥ g i) * (outer (g i) ⬝ᵥ outer (g j)) := by
      rw [show outer (g i) ⬝ᵥ outer (g j) = ∑ ij, outer (g i) ij * outer (g j) ij by rfl,
        Finset.mul_sum]
      refine sum_congr rfl fun ij _ => ?_
      rw [dotProduct_comm (g j) (g i)]
      ring
    _ = _ := by rw [outer_dot,dotProduct_comm (g j) (g i)]; ring

lemma linear_dot (a : T → ι → ℝ) (c : T → ℝ) (z : ι → ℝ) :
    linear a c ⬝ᵥ z = ∑ t, c t * (a t ⬝ᵥ z) := by
  simp only [linear,sum_dotProduct,smul_dotProduct,smul_eq_mul]

variable [DecidableEq ι]

omit [Fintype ι] in
lemma white_sign {p : Law Y} {v : Y → ι → ℝ} (h : White p v)
    {s : Y → ℝ} (hs : ∀ y, s y ^ 2 = 1) :
    White p (fun y => s y • v y) := by
  have e (y : Y) : projector (s y • v y) = projector (v y) := by
    ext i j
    simp only [projector,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination v y i * v y j * hs y
  simpa only [White,second,e] using h

namespace Model
variable (m : Model T ι) {p : Law Y} (o : Obs p Z)

def Accurate (v : Y → ι → ℝ) (j : ℕ) (b : ℝ) : Prop :=
  ∀ h : ι → ℝ, o.risk (fun y => h ⬝ᵥ v y) ≤ b * quad (m.F j) h

lemma accurate_init {v : Y → ι → ℝ} (h : White p v) : m.Accurate o v 1 1 := by
  intro u
  rw [one_mul]
  refine (o.risk_le_sq _).trans ?_
  rw [white_quad h,← quad_one]
  exact (m.wmin.trans (m.above 1)) u

def transformed (v : Y → ι → ℝ) (j : ℕ) (y : Y) : ι → ℝ :=
  (root (m.psd j))⁻¹ *ᵥ v y

omit [Fintype Y] in
lemma transformed_scale (v : Y → ι → ℝ) (j : ℕ) (h : ι → ℝ) (y : Y) :
    h ⬝ᵥ m.transformed v j y = ((root (m.psd j))⁻¹ *ᵥ h) ⬝ᵥ v y := by
  rw [transformed,mv_dot,inv_symm (root_pd (m.pd j))]

omit [Fintype Y] in
lemma transformed_test (v : Y → ι → ℝ) (j : ℕ) (y : Y) (t : T) :
    m.g j t ⬝ᵥ m.transformed v j y = m.a t ⬝ᵥ v y := by
  rw [g,transformed_scale,mulVec_mulVec,left_inv (root_pd (m.pd j)),one_mulVec]

omit [Fintype Y] in
lemma transformed_linear (v : Y → ι → ℝ) (j : ℕ) (c : T → ℝ) (y : Y) :
    linear (m.g j) c ⬝ᵥ m.transformed v j y = linear m.a c ⬝ᵥ v y := by
  simp only [linear_dot,transformed_test]

lemma transformed_sq {v : Y → ι → ℝ} (h : White p v) (j : ℕ) :
    p.E (fun y => m.transformed v j y ⬝ᵥ m.transformed v j y) = ((m.F j)⁻¹).trace := by
  simp only [transformed,← quad_gram,inv_root_gram (m.pd j),white_trace h]

lemma transformed_risk {v : Y → ι → ℝ} {j : ℕ} {b : ℝ} (h : m.Accurate o v j b)
    (u : ι → ℝ) :
    o.risk (fun y => u ⬝ᵥ m.transformed v j y) ≤ b * (u ⬝ᵥ u) := by
  simp only [transformed_scale]
  have t := h ((root (m.psd j))⁻¹ *ᵥ u)
  rw [← quad_compress,inv_root_congr (m.pd j),quad_one] at t
  exact t

variable [DecidableEq Y]

def observe (v : Y → ι → ℝ) (j : ℕ) : Obs p (Z × Y) :=
  o.refineBy fun z => gaussian (o.post z) (m.transformed v j)
    (div_nonneg (by norm_num : 0 ≤ (4:ℝ)) m.kpos.le)

lemma observe_risk (v : Y → ι → ℝ) (j : ℕ) (f : Y → ℝ) :
    (m.observe o v j).risk f ≤ o.risk f := o.risk_decrease _ _

lemma observe_charge {v : Y → ι → ℝ} (h : White p v) (j : ℕ) {n : ℝ}
    (hn : (Fintype.card ι:ℝ) ≤ n) (hn' : 1 ≤ n) :
    (m.observe o v j).cost ≤ o.cost + (log (2*n) * (4/m.k * ((m.F j)⁻¹).trace) + 2) := by
  rw [observe,Obs.cost_refine]
  refine add_le_add le_rfl ((o.q.E_mono (fun z _ => gaussian_cost (o.post z)
    (m.transformed v j) (div_nonneg (by norm_num) m.kpos.le) hn hn')).trans_eq ?_)
  rw [Law.E_add,Law.E_const,Law.E_mul_left,Law.E_mul_left,o.avg,m.transformed_sq h]

lemma observe_controls {v : Y → ι → ℝ} {j : ℕ} {b : ℝ} (h : m.Accurate o v j b)
    (ht : ∀ t y, m.a t ⬝ᵥ v y = 0 ∨ m.a t ⬝ᵥ v y = 1) (c : T → ℝ) :
    (m.observe o v j).risk (fun y => linear m.a c ⬝ᵥ v y) ≤
      (m.k^2 / 4) * (b * quad (pwr (m.K j) 3) c) := by
  have ha : 0 < 4/m.k := div_pos (by norm_num) m.kpos
  let w := m.transformed v j
  let g := m.g j
  have hg (t y) : g t ⬝ᵥ w y = 0 ∨ g t ⬝ᵥ w y = 1 := by
    unfold w g
    rw [transformed_test]
    exact ht _ _
  have h1 := o.q.E_mono fun z _ => binary_risk (o.post z) w ha g c hg
  rw [Law.E_mul_left,Law.E_sum] at h1
  rw [observe,Obs.risk_refine,m.K_gram,← cubic_sq]
  simp only [w,g,transformed_linear] at h1
  have he : 4 / (4 / m.k)^2 = m.k^2 / 4 := by
    have hk := m.kpos
    field_simp
  rw [he] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.mul_sum]
  exact sum_le_sum fun ij _ => m.transformed_risk o h _

lemma observe_accurate {v : Y → ι → ℝ} {j : ℕ} {b : ℝ} (h : m.Accurate o v j b)
    (hb : 0 ≤ b) (hw : White p v)
    (ht : ∀ t y, m.a t ⬝ᵥ v y = 0 ∨ m.a t ⬝ᵥ v y = 1) :
    m.Accurate (m.observe o v j) v (j+1) (b/2 + 2/m.M) := by
  intro z
  obtain ⟨c,hc⟩ := m.attain j z
  have hr := (m.observe o v j).risk_triangle (fun y => z ⬝ᵥ v y)
    (fun y => linear m.a c ⬝ᵥ v y)
  simp only [← sub_dotProduct,white_quad hw] at hr
  refine hr.trans ?_
  have h1 := m.observe_controls o h ht c
  have h2 := m.rmin (z - linear m.a c)
  rw [quad_one] at h2
  have h3 : m.M * quad m.R (z - linear m.a c) ≤ quad (m.F (j+1)) z := by
    rw [hc,objective,← add_assoc]
    exact le_add_of_nonneg_left (add_nonneg (quad_nonneg m.hw.posSemidef z)
      (quad_nonneg (m.toll_psd (m.psd _)) c))
  have h4 : m.k^2 * quad (pwr (m.K j) 3) c ≤ quad (m.F (j+1)) z := by
    rw [hc,objective_eq,← K]
    linarith [quad_nonneg m.hw.posSemidef z,
      mul_nonneg m.kpos.le (quad_nonneg (pwr_psd (m.K_psd j) 2) c),
      mul_nonneg m.Mpos.le (quad_nonneg m.hr.posSemidef (z - linear m.a c))]
  have h5 := mul_le_mul_of_nonneg_left h3 (div_nonneg (by norm_num : (0:ℝ) ≤ 2) m.Mpos.le)
  rw [← mul_assoc,div_mul_cancel₀ _ m.Mpos.ne'] at h5
  linarith [mul_le_mul_of_nonneg_left h4 hb]

end Model
end LogRank.SongZhang.Gram
