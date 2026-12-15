module

public import LogRank.ScaleTransfer.Spec
public import Mathlib.Tactic.FunProp

/-!
# Complex coordinates for the product estimate

The dot product in the polynomial arguments is bilinear. We write the
conjugation explicitly when taking a Hilbert space norm or projection.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H J I : Type} [Fintype H] [Fintype J] {r : ℝ}

lemma cnorm_nn (x : H → ℂ) : 0 ≤ cnorm x := sqrt_nonneg _

lemma cnorm_sq (x : H → ℂ) : cnorm x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma cnorm_iff {x : H → ℂ} (hr : 0 ≤ r) :
    cnorm x ≤ r ↔ ∑ i, ‖x i‖ ^ 2 ≤ r^2 := by
  rw [cnorm, sqrt_le_iff, and_iff_right hr]

lemma cnorm_mul (x : H → ℂ) : x ⬝ᵥ star x = ((cnorm x ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.mul_conj,
    cnorm_sq,Complex.ofReal_sum,Complex.normSq_eq_norm_sq]

lemma cnorm_star_mul (x : H → ℂ) : star x ⬝ᵥ x = ((cnorm x ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm, cnorm_mul]

lemma cnorm_eq (x : H → ℂ) : cnorm x ^ 2 = (x ⬝ᵥ star x).re := by
  rw [cnorm_mul,Complex.ofReal_re]

lemma cnorm_star (x : H → ℂ) : cnorm (star x) = cnorm x := by
  simp only [cnorm,Pi.star_apply,norm_star]

lemma cnorm_zero : cnorm (0 : H → ℂ) = 0 := by simp [cnorm]

lemma cnorm_coord (x : H → ℂ) (i : H) : ‖x i‖ ≤ cnorm x := by
  refine le_of_sq_le_sq ?_ (cnorm_nn _)
  rw [cnorm_sq]
  exact single_le_sum (fun j _ => sq_nonneg ‖x j‖) (mem_univ i)

lemma cnorm_eq_zero {x : H → ℂ} : cnorm x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun h => h ▸ cnorm_zero⟩
  funext i
  exact norm_le_zero_iff.mp ((cnorm_coord x i).trans_eq h)

lemma cs (x y : H → ℂ) : ‖x ⬝ᵥ y‖ ≤ cnorm x * cnorm y := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖x i‖) (fun i => ‖y i‖)

lemma cnorm_smul (c : ℂ) (v : H → ℂ) : cnorm (c • v) = ‖c‖ * cnorm v := by
  simp only [cnorm,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,
    ← Finset.mul_sum, sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]

lemma cnorm_real_smul (c : ℝ) (v : H → ℂ) : cnorm ((c:ℂ) • v) = |c| * cnorm v := by
  rw [cnorm_smul,Complex.norm_real,Real.norm_eq_abs]

lemma cnorm_add_sq (x y : H → ℂ) :
    cnorm (x + y)^2 = cnorm x^2 + cnorm y^2 + 2*(x ⬝ᵥ star y).re := by
  simp only [cnorm_sq, Pi.add_apply,Complex.sq_norm,Complex.normSq_add,dotProduct,
    Pi.star_apply, Complex.star_def, Complex.re_sum, sum_add_distrib, ← Finset.mul_sum]

lemma cnorm_sub_sq (x y : H → ℂ) :
    cnorm (x - y)^2 = cnorm x^2 + cnorm y^2 - 2*(x ⬝ᵥ star y).re := by
  simp only [cnorm_sq, Pi.sub_apply,Complex.sq_norm,Complex.normSq_sub,dotProduct,
    Pi.star_apply, Complex.star_def, Complex.re_sum, sum_add_distrib,sum_sub_distrib,
    ← Finset.mul_sum]

lemma cnorm_add (x y : H → ℂ) : cnorm (x+y) ≤ cnorm x + cnorm y := by
  have h := (Complex.re_le_norm _).trans (cs x (star y))
  rw [cnorm_star] at h
  refine le_of_sq_le_sq ?_ (add_nonneg (cnorm_nn _) (cnorm_nn _))
  rw [cnorm_add_sq]
  linarith

lemma cnorm_neg (x : H → ℂ) : cnorm (-x) = cnorm x := by simp [cnorm]

lemma cnorm_sub (x y : H → ℂ) : cnorm (x-y) ≤ cnorm x + cnorm y := by
  simpa only [sub_eq_add_neg,cnorm_neg] using cnorm_add x (-y)

lemma cnorm_sum (s : Finset I) (x : I → H → ℂ) :
    cnorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, cnorm (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [cnorm_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (cnorm_add _ _).trans (add_le_add_right ih _)

def unitDual (v : H → ℂ) : H → ℂ := (cnorm v : ℂ)⁻¹ • star v

lemma dual_pair (v : H → ℂ) : v ⬝ᵥ unitDual v = (cnorm v : ℂ) := by
  rw [unitDual, dotProduct_smul, smul_eq_mul, cnorm_mul, Complex.ofReal_pow, sq]
  by_cases h : (cnorm v:ℂ) = 0
  · simp [h]
  rw [inv_mul_cancel_left₀ h]

lemma dual_one {v : H → ℂ} (hv : 0 < cnorm v) : cnorm (unitDual v) = 1 := by
  rw [unitDual,cnorm_smul,cnorm_star,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hv,inv_mul_cancel₀ hv.ne']

lemma dual_le (v : H → ℂ) : cnorm (unitDual v) ≤ 1 := by
  rcases (cnorm_nn v).eq_or_lt with h|h
  · simp [unitDual,← h,cnorm_zero]
  exact (dual_one h).le

lemma cnorm_dual_bound {v : H → ℂ}
    (h : ∀ u, cnorm u ≤ 1 → ‖v ⬝ᵥ u‖ ≤ r) : cnorm v ≤ r := by
  have hu := h _ (dual_le v)
  rwa [dual_pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _)] at hu

lemma continuous_cnorm : Continuous (cnorm (V := H)) := by unfold cnorm; fun_prop

lemma compact_cball (H : Type) [Fintype H] {r : ℝ} (hr : 0 ≤ r) :
    IsCompact {x : H → ℂ | cnorm x ≤ r} := by
  apply (isCompact_closedBall (0 : H → ℂ) r).of_isClosed_subset
    (isClosed_le continuous_cnorm continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => (cnorm_coord x i).trans hx

/-- Complexification by entrywise inclusion of real coordinates. -/
def lift (v : H → ℝ) : H → ℂ := fun i => v i

lemma cnorm_lift (v : H → ℝ) : cnorm (lift v) = vnorm v := by
  simp only [cnorm,vnorm,lift,Complex.norm_real,Real.norm_eq_abs,sq_abs,dot_sq]

lemma dot_lift (v w : H → ℝ) :
    lift v ⬝ᵥ lift w = ((v ⬝ᵥ w:ℝ):ℂ) := by
  simp only [dotProduct,lift,Complex.ofReal_sum,Complex.ofReal_mul]

lemma cnorm_parts (v : H → ℂ) :
    cnorm v ^ 2 = vnorm (fun i => (v i).re)^2 + vnorm (fun i => (v i).im)^2 := by
  simp only [cnorm_sq,vnorm_sq,Complex.sq_norm,Complex.normSq_apply,dotProduct,sum_add_distrib]

omit [Fintype J] in
lemma mul_lift (A : Matrix J H ℝ) (v : H → ℝ) :
    A.map Complex.ofReal *ᵥ lift v = lift (A *ᵥ v) := by
  funext i
  exact dot_lift _ _

omit [Fintype J] in
lemma mul_re (A : Matrix J H ℝ) (v : H → ℂ) :
    (fun i => ((A.map Complex.ofReal *ᵥ v) i).re) = A *ᵥ (fun i => (v i).re) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply,
    Complex.re_sum,Complex.re_ofReal_mul]

omit [Fintype J] in
lemma mul_im (A : Matrix J H ℝ) (v : H → ℂ) :
    (fun i => ((A.map Complex.ofReal *ᵥ v) i).im) = A *ᵥ (fun i => (v i).im) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply,
    Complex.im_sum,Complex.im_ofReal_mul]

lemma boundC {A : Matrix J H ℝ} (h : Bound A r) (hr : 0 ≤ r) (v : H → ℂ) :
    cnorm (A.map Complex.ofReal *ᵥ v) ≤ r * cnorm v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hr (cnorm_nn _))
  rw [mul_pow,cnorm_parts,cnorm_parts,mul_re,mul_im,mul_add]
  exact add_le_add (by rw [← mul_pow]; exact pow_le_pow_left₀ (vnorm_nn _) (h _) _)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (vnorm_nn _) (h _) _)

end LogRank.ScaleTransfer.Coord
