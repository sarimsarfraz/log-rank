module
public import LogRank.TangentArity.Phases

/-! An analytic insertion built from two finite projective measurements. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]

def alteration (F : Measurement A I) (c : A → ℝ) (u : I → ℝ) : ℝ :=
  ∑ j, c j * quad (F.F j) u

def insertMap (T : Mat I) (F : Measurement A I) (G : Measurement B I)
    (c : A → ℝ) (d : B → ℝ) (z : ℂ) :=
  T.map Complex.ofReal * rotation F c z * rotation G d z

variable (T : Mat I) (F : Measurement A I) (G : Measurement B I) (c : A → ℝ) (d : B → ℝ)

lemma insert_strip : OnStrip (insertMap T F G c d) :=
  ((OnStrip.const _).mul (rotation_strip F c)).mul (rotation_strip G d)

lemma insert_zero (u : I → ℝ) (h : Tᵀ *ᵥ u = u) :
    (insertMap T F G c d 0)ᵀ *ᵥ lift u = lift u := by
  rw [insertMap,rotation_zero,rotation_zero,Matrix.mul_one,Matrix.mul_one]
  change opC Tᵀ (lift u) = _
  rw [opC_lift,h]

lemma insert_left (u : I → ℝ) (hu : u ⬝ᵥ u = 1) (h : Tᵀ *ᵥ u = u) {z : ℂ}
    (hz : z.re = 0) :
    cnorm ((insertMap T F G c d z)ᵀ *ᵥ lift u) ≤ 1 := by
  rw [insertMap,transpose_mul,transpose_mul,← mulVec_mulVec,← mulVec_mulVec,
    rotation_left G d hz,rotation_left F c hz]
  change cnorm (opC Tᵀ (lift u)) ≤ 1
  rw [opC_lift,h,cnorm_lift]
  apply le_of_sq_le_sq _ zero_le_one
  rw [CubeJets.vnorm_sq,hu,one_pow]

lemma rotation_deriv (u : I → ℂ) (i : I) :
    HasDerivAt (fun z => (rotation F c z *ᵥ u) i)
      ((spectralSum F (fun j => (c j:ℂ)) *ᵥ u) i) 0 := by
  simp only [rotation,spectralSum,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hh := (((hasDerivAt_id' (0:ℂ)).mul_const (c j:ℂ)).cexp).mul_const
    (((F.F j).map Complex.ofReal *ᵥ u) i)
  simpa only [zero_mul,Complex.exp_zero,one_mul] using hh

lemma rotation_quad (u : I → ℝ) :
    lift u ⬝ᵥ (spectralSum F (fun j => (c j:ℂ)) *ᵥ lift u) =
      (alteration F c u:ℂ) := by
  simp only [spectralSum,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,
    smul_eq_mul,mul_lift,dot_lift,alteration,quad,Complex.ofReal_sum,Complex.ofReal_mul]

omit [DecidableEq I] in
lemma derivative_dot {v w : ℂ → I → ℂ} {v' w' : I → ℂ}
    (hv : ∀ i, HasDerivAt (fun z => v z i) (v' i) 0)
    (hw : ∀ i, HasDerivAt (fun z => w z i) (w' i) 0) :
    HasDerivAt (fun z => v z ⬝ᵥ w z) (v' ⬝ᵥ w 0 + v 0 ⬝ᵥ w') 0 := by
  simp only [dotProduct,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hv i).mul (hw i)

lemma insert_pair (u : I → ℝ) (h : Tᵀ *ᵥ u = u) (z : ℂ) :
    lift u ⬝ᵥ insertMap T F G c d z *ᵥ lift u =
      (rotation F c z *ᵥ lift u) ⬝ᵥ (rotation G d z *ᵥ lift u) := by
  rw [insertMap,← mulVec_mulVec,← mulVec_mulVec]
  change lift u ⬝ᵥ opC T _ = _
  rw [dotProduct_comm,opC_dot,opC_lift,h,dotProduct_comm,← dotProduct_transpose_mulVec]
  unfold rotation
  rw [spectralSum_transpose,dotProduct_comm]

theorem insert_deriv (u : I → ℝ) (h : Tᵀ *ᵥ u = u) :
    HasDerivAt (fun z => lift u ⬝ᵥ insertMap T F G c d z *ᵥ lift u)
      ((alteration F c u + alteration G d u:ℝ):ℂ) 0 := by
  simp_rw [insert_pair T F G c d u h]
  have hh := derivative_dot (v := fun z => rotation F c z *ᵥ lift u)
    (w := fun z => rotation G d z *ᵥ lift u)
    (rotation_deriv F c (lift u)) (rotation_deriv G d (lift u))
  rw [rotation_zero,rotation_zero,one_mulVec,dotProduct_comm _ (lift u),
    rotation_quad,rotation_quad] at hh
  rw [Complex.ofReal_add]
  exact hh

lemma mean_alteration {X : Type} [Fintype X] {μ : Law X} (a : Signal μ I) :
    μ.E (fun x => alteration F c (a.v x)) = (F.law a.ensemble.state).E c := by
  simp only [alteration,Law.E_sum,Law.E_mul_left]
  change ∑ j, c j * a.ensemble.μ.E (a.ensemble.test (F.F j)) = _
  simp_rw [a.ensemble.mean_test,mul_comm (c _)]
  rfl

end LogRank.TangentArity

