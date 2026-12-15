module
public import LogRank.PPTPacking.Geometry

/-!
# Encoding a normalized difference of pure states by two signed blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I : Type} [Fintype I] {u c : I → ℝ} {R : ℝ}

/-- Read the difference of two diagonal blocks. -/
def signed (A : Mat (Bool × I)) : Mat I :=
  Matrix.of fun i j => A (true,i) (true,j) - A (false,i) (false,j)

lemma align (hu : UnitVec u) (c : I → ℝ) :
    ∃ v, UnitVec v ∧ ray v = ray u ∧ gap v c = gap u c ∧ 0 ≤ ∑ i, v i * c i := by
  rcases le_total 0 (∑ i, u i * c i) with h|h
  · exact ⟨u,hu,rfl,rfl,h⟩
  refine ⟨fun i => -u i,?_,?_,?_,?_⟩
  · simpa only [UnitVec,neg_sq] using hu
  · ext i j
    simp only [ray_apply,Complex.ofReal_neg,neg_mul_neg]
  · simp only [gap,neg_mul,sum_neg_distrib,neg_sq]
  · simpa only [neg_mul,sum_neg_distrib,neg_nonneg] using h

def wave (u c : I → ℝ) (R : ℝ) : Bool × I → ℝ :=
  fun z => ((u z.2 - c z.2) / R + if z.1 then u z.2 + c z.2 else -(u z.2 + c z.2)) / 4

lemma wave_mass (hu : UnitVec u) (hc : UnitVec c) (hR : 0 < R)
    (h : gap u c ≤ R^2) (ha : 0 ≤ ∑ i, u i * c i) :
    ∑ z, wave u c R z ^ 2 ≤ 1 := by
  unfold UnitVec at hu hc
  let t := ∑ i, u i * c i
  have hs : ∑ i, (u i - c i)^2 = 2 - 2*t := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,hu,hc,mul_assoc,← Finset.mul_sum]
    dsimp [t]
    ring
  have ht : ∑ i, (u i + c i)^2 = 2 + 2*t := by
    simp only [add_sq,sum_add_distrib,hu,hc,mul_assoc,← Finset.mul_sum]
    dsimp [t]
    ring
  have hl : t ≤ 1 := by
    have h' : 0 ≤ ∑ i, (u i - c i)^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h',hs]
  have hg : 2 - 2*t ≤ 2 * R^2 := by
    change 1 - t^2 ≤ R^2 at h
    change 0 ≤ t at ha
    nlinarith
  have hw (i : I) : wave u c R (true,i)^2 + wave u c R (false,i)^2 =
      ((u i - c i)^2 / R^2 + (u i + c i)^2)/8 := by
    simp only [wave,ite_true,Bool.false_eq_true,ite_false]
    ring
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  simp only [hw,← Finset.sum_div,sum_add_distrib,hs,ht]
  have hd := (div_le_iff₀ (by positivity : 0 < R^2)).mpr hg
  linarith

lemma state_of_wave (hc : UnitVec c) (v : Bool × I → ℝ) (hv : ∑ z, v z ^ 2 ≤ 1) :
    ∃ σ : State (Bool × I), signed σ.A = signed (ray v) := by
  let m := ∑ z, v z ^ 2
  let w : Bool × I → ℝ := fun z => c z.2
  have ew : ∑ z, w z ^ 2 = 2 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    dsimp only [w]
    rw [show ∑ i, c i ^ 2 = 1 from hc]
    norm_num
  let A := ray v + ((1-m)/2) • ray w
  have hp : A.PosSemidef :=
    (ray_psd v).add ((ray_psd w).smul (div_nonneg (sub_nonneg.mpr hv) (by norm_num)))
  have ht : A.trace = 1 := by
    dsimp only [A]
    rw [trace_add,trace_smul,ray_trace,ray_trace,ew,Complex.real_smul]
    dsimp only [m]
    push_cast
    ring
  refine ⟨⟨A,hp,ht⟩,?_⟩
  ext i j
  simp only [A,signed,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,ray_apply,w]
  abel

/-- A single density matrix represents the projector difference divided by 4R.
The center is fixed for the whole ball. -/
theorem polarize (hu : UnitVec u) (hc : UnitVec c) (hR : 0 < R)
    (h : gap u c ≤ R^2) :
    ∃ σ : State (Bool × I), (4*R) • signed σ.A = ray u - ray c := by
  obtain ⟨v,hv,he,hd,ha⟩ := align hu c
  obtain ⟨σ,hσ⟩ := state_of_wave hc (wave v c R) (wave_mass hv hc hR (hd.trans_le h) ha)
  refine ⟨σ,?_⟩
  rw [hσ,← he]
  ext i j
  simp only [Matrix.smul_apply,signed,Matrix.of_apply,ray_apply,Matrix.sub_apply,wave,
    ite_true,Bool.false_eq_true,ite_false,Complex.real_smul]
  push_cast
  have hr := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp
  ring

end LogRank.PPT.Packing
