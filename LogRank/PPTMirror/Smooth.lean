module
public import LogRank.PPTMirror.Loss
public import LogRank.PPTLimit.Smooth

/-! Continuity along a single binary perturbation, including after taking partial traces. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

open Filter Topology Limit

variable (U G : State X)

lemma smooth_limit : Tendsto (fun n => (smooth n U G).A) atTop (𝓝 G.A) := by
  simp only [smooth_A]
  simpa using (step_zero.smul (tendsto_const_nhds (x := U.A))).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub step_zero).smul (tendsto_const_nhds (x := G.A)))

lemma right_smooth (e : I × J ≃ X) (n : ℕ) :
    ((smooth n U G).pull e).rightMarg =
      smooth n (U.pull e).rightMarg (G.pull e).rightMarg := by
  apply State.ext
  ext i j
  simp only [smooth_A,State.rightMarg_apply,State.pull_apply,Matrix.smul_apply,
    Matrix.add_apply,sum_add_distrib,Finset.smul_sum]

variable [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K]

lemma entropy_limit : Tendsto (fun n => (smooth n U G).H) atTop (𝓝 G.H) := by
  have h : Tendsto (fun n => step n * U.H + (1-step n) * G.H) atTop (𝓝 G.H) := by
    simpa using (step_zero.mul_const U.H).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub step_zero).mul_const G.H)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h (by simpa using coin_zero.add h)
    (fun n => entropy_lower n U G) (fun n => entropy_upper n U G)

lemma conditional_limit (e : (I × J) × K ≃ X) :
    Tendsto (fun n => conditional (smooth n U G) e) atTop (𝓝 (conditional G e)) := by
  simp only [conditional,right_smooth]
  exact (((entropy_limit _ _).add (entropy_limit _ _)).sub (entropy_limit _ _)).sub
    (entropy_limit _ _)

theorem nonneg (e : (I × J) × K ≃ X) : 0 ≤ conditional G e := by
  obtain ⟨Y,hY⟩ := full G
  exact ge_of_tendsto (conditional_limit Y G e)
    (Eventually.of_forall fun n => nonneg_pd e (smooth_pos n hY G))

end LogRank.PPT.Mirror
