module
public import LogRank.SongZhang.MixedSpec
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination

/-!
# A finite mixture controlling all quadratic tests

The choices need not be bounded, or even form a finite set. We separate
the open set of small quadratic forms from the convex hull of all
upper bounds on available choices. The separator is a positive functional,
hence after normalization a density matrix.
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Mix
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma quad_add (A B : Mat ι) (v : ι → ℝ) : quad (A+B) v = quad A v + quad B v := by
  simp only [quad_trace,add_mul,trace_add]

omit [DecidableEq ι] in
lemma quad_cap {A : Mat ι} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, |A i j| ≤ r)
    (v : ι → ℝ) : quad A v ≤ (Fintype.card ι:ℝ) * r * (v ⬝ᵥ v) := by
  simp only [quad,mulVec,dotProduct,mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, (r/2*(v i*v i) + r/2*(v j*v j)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul]
      calc
        _ ≤ |v i| * (r * |v j|) := by gcongr; exact h i j
        _ ≤ _ := by
          have h₁ := mul_nonneg hr (sq_nonneg (|v i| - |v j|))
          rw [sub_sq,sq_abs,sq_abs] at h₁
          linarith
    _ = _ := by
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      ring

private def small (ι : Type) [Fintype ι] (b : ℝ) : Set (Mat ι) :=
  {A | ∀ v, quad A v ≤ b * (v ⬝ᵥ v)}

omit [DecidableEq ι] in
private lemma convex_small (b : ℝ) : Convex ℝ (small ι b) := by
  intro A hA B hB x y hx hy hxy v
  rw [quad_add,quad_smul,quad_smul]
  calc
    _ ≤ x*(b * (v ⬝ᵥ v)) + y*(b * (v ⬝ᵥ v)) := by gcongr; exact hA v; exact hB v
    _ = _ := by rw [← add_mul,hxy,one_mul]

private lemma interior_small (hd : 0 < (Fintype.card ι:ℝ)) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    b • (1 : Mat ι) ∈ interior (small ι (b+δ)) := by
  let D := b • (1 : Mat ι)
  let U : Set (Mat ι) := {A | ∀ i j, |A i j - D i j| < δ/Fintype.card ι}
  have ho : IsOpen U := by
    unfold U
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const
    have hc : Continuous (fun A : Mat ι => A i j) := by
      exact (continuous_apply j).comp (continuous_apply i)
    exact (hc.sub continuous_const).abs
  have hD : D ∈ U := by
    intro i j
    rw [sub_self,abs_zero]
    exact div_pos hδ hd
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds hD) ?_)
  intro A hA v
  have h := quad_cap (A := A - D) (div_pos hδ hd).le
    (fun i j => (hA i j).le) v
  rw [quad_sub,mul_div_cancel₀ _ hd.ne'] at h
  unfold D at h
  rw [quad_smul,quad_one] at h
  linarith

private lemma represent (f : StrongDual ℝ (Mat ι))
    (hf : ∀ A, (∀ v, 0 ≤ quad A v) → 0 ≤ f A) :
    ∃ H : Mat ι, H.PosSemidef ∧ ∀ A, f A = (A*H).trace := by
  let H : Mat ι := Matrix.of fun i j => f (Matrix.single j i 1)
  have rep (A : Mat ι) : f A = (A*H).trace := by
    rw [A.matrix_eq_sum_single]
    simp only [map_sum,Finset.sum_mul,trace_sum,trace_single_mul,smul_eq_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one,H,Matrix.of_apply] using
      f.map_smul (A i j) (Matrix.single i j 1)
  have anti (i j : ι) : f (Matrix.single i j 1) ≤ f (Matrix.single j i 1) := by
    rw [← sub_nonneg,← map_sub]
    refine hf _ fun v => ?_
    rw [quad_sub]
    simp only [quad_trace,trace_single_mul,projector,vecMulVec_apply,smul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨H,PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_,rep⟩
  · apply IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact le_antisymm (anti i j) (anti j i)
  · intro v
    rw [star_trivial]
    change 0 ≤ quad H v
    rw [quad_trace,trace_mul_comm,← rep]
    exact hf _ fun w => quad_nonneg (posSemidef_projector v) w

/-- A finite mixture meets all directions simultaneously, up to
arbitrarily small additive error, when each density matrix can be met. -/
theorem minimax (M : Ω → Mat ι) (hd : 0 < (Fintype.card ι:ℝ))
    {b δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ Q : State ι, ∃ ω, (M ω * Q.A).trace ≤ b) :
    ∃ (J : Type) (_ : Fintype J) (p : Law J) (w : J → Ω),
      ∀ a, p.E (fun j => quad (M (w j)) a) ≤ (b+δ) * (a ⬝ᵥ a) := by
  let S : Set (Mat ι) := {B | ∃ ω, ∀ v, quad (M ω) v ≤ quad B v}
  have mem (ω : Ω) : M ω ∈ S := ⟨ω,fun _ => le_rfl⟩
  let U := interior (small ι (b+δ))
  have hc : b • (1 : Mat ι) ∈ U := interior_small hd b hδ
  by_cases hg : Disjoint U (convexHull ℝ S)
  · obtain ⟨f,α,hU,hS⟩ := geometric_hahn_banach_open
      (convex_small (ι := ι) (b+δ)).interior isOpen_interior (convex_convexHull ℝ S) hg
    have hlow (B : Mat ι) (hB : B ∈ S) := hS B (subset_convexHull ℝ S hB)
    have hhigh : b * f 1 < α := by simpa only [map_smul,smul_eq_mul] using hU _ hc
    let Q₀ : State ι := ⟨(Fintype.card ι:ℝ)⁻¹ • (1 : Mat ι),
      PosSemidef.one.smul (inv_nonneg.mpr hd.le), by rw [trace_smul,trace_one,
        smul_eq_mul,inv_mul_cancel₀ hd.ne']⟩
    obtain ⟨ω,_⟩ := hs Q₀
    have hω := hlow _ (mem ω)
    have hf (A : Mat ι) (hA : ∀ v, 0 ≤ quad A v) : 0 ≤ f A := by
      by_contra! hneg
      let t := (f (M ω) - α + 1) / (-f A)
      have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have hm : M ω + t • A ∈ S := by
        refine ⟨ω,fun v => ?_⟩
        rw [quad_add,quad_smul]
        exact le_add_of_nonneg_right (mul_nonneg ht (hA v))
      have h₁ := hlow _ hm
      rw [map_add,map_smul,smul_eq_mul] at h₁
      have h₂ : t * (-f A) = f (M ω) - α + 1 := div_mul_cancel₀ _ (by linarith)
      linarith
    have hf1 : 0 < f 1 := by
      have hx := hf 1 (fun v => quad_nonneg PosSemidef.one v)
      refine hx.lt_of_ne fun hz => ?_
      have : Nonempty ι := Fintype.card_pos_iff.mp (by exact_mod_cast hd)
      obtain ⟨t,ht⟩ := Finite.exists_max (fun ij : ι × ι => |M ω ij.1 ij.2|)
      let r := (Fintype.card ι:ℝ) * |M ω t.1 t.2|
      have h := hf (r • (1 : Mat ι) - M ω) (fun v => by
        rw [quad_sub,quad_smul,quad_one]
        exact sub_nonneg.mpr (quad_cap (abs_nonneg _) (fun i j => ht (i,j)) v))
      rw [map_sub,map_smul,smul_eq_mul] at h
      rw [← hz] at h hhigh
      linarith
    obtain ⟨H,hH,hrep⟩ := represent f hf
    let Q : State ι := ⟨(f 1)⁻¹ • H,hH.smul (inv_nonneg.mpr hf1.le),by
      have h : H.trace = f 1 := by simpa only [one_mul] using (hrep 1).symm
      rw [trace_smul,h,smul_eq_mul,inv_mul_cancel₀ hf1.ne']⟩
    obtain ⟨z,hz⟩ := hs Q
    change (M z * ((f 1)⁻¹ • H)).trace ≤ b at hz
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,← hrep,inv_mul_le_iff₀ hf1] at hz
    linarith [hlow _ (mem z)]
  · obtain ⟨A,hA,hS⟩ := Set.not_disjoint_iff.mp hg
    obtain ⟨J,hJ,p,B,hp,hp1,hB,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hS
    choose w hw using hB
    refine ⟨J,hJ,⟨p,hp,hp1⟩,w,fun v => ?_⟩
    have hc := interior_subset hA v
    rw [quad_sum] at hc
    refine le_trans ?_ hc
    refine sum_le_sum fun j _ => ?_
    rw [quad_smul]
    exact mul_le_mul_of_nonneg_left (hw j v) (hp j)

end LogRank.SongZhang.Mix
