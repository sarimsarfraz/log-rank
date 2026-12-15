module
public import LogRank.PPTLinear.Bounds

/-!
# Faithful perturbations and midpoint identities
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Limit

variable {J : Type} [Fintype J] [DecidableEq J]

lemma quadratic_smul (A : State J) (D : Mat J) (t : ℝ) :
    quadratic A (t • D) = t^2 * quadratic A D := by
  simp only [quadratic,sq,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,mul_assoc]

lemma quadratic_nn {A : State J} (ha : A.A.PosDef) {D : Mat J} (hd : D.IsHermitian) :
    0 ≤ quadratic A D := by
  rw [quadratic,sq,← Matrix.mul_assoc,trace_mul_cycle]
  have h := ha.inv.posSemidef.conjTranspose_mul_mul_same D
  rw [hd.eq] at h
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

def mid (A B : State J) : State J where
  A := (1/2:ℝ) • (A.A + B.A)
  psd := (A.psd.add B.psd).smul (by norm_num)
  tr := by rw [trace_smul,trace_add,A.tr,B.tr,Complex.real_smul]; norm_num

omit [DecidableEq J] in
lemma mid_sum (A B : State J) : A.A = (mid A B).A + (mid A B).A - B.A := by
  rw [mid,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul,add_sub_cancel_right]

lemma rel_mid (A B : State J) : rel A B = rel A (mid A B) + rel (mid A B) B +
    (rel (mid A B) B + rel B (mid A B)) := by
  unfold rel
  rw [mid_sum A B]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,trace_add,trace_sub,
    Complex.add_re,Complex.sub_re]
  ring

/-- The family need only agree with its affine expression eventually. -/
def Perturb (τ : State J) (H : Mat J) (A : ℕ → State J) : Prop :=
  ∀ᶠ n in atTop, (A n).A.PosDef ∧ (A n).A = τ.A + step n • H

variable {τ : State J} {H K : Mat J} {A B : ℕ → State J}

omit [DecidableEq J] in
lemma Perturb.midpoint (ha : Perturb τ H A) (hb : Perturb τ K B) :
    Perturb τ ((1/2:ℝ) • (H+K)) (fun n => mid (A n) (B n)) := by
  filter_upwards [ha,hb] with n h₁ h₂
  refine ⟨(h₁.1.add_posSemidef (B n).psd).smul (by norm_num : (0:ℝ)<1/2),?_⟩
  change (1/2:ℝ) • ((A n).A + (B n).A) = _
  rw [h₁.2,h₂.2,add_add_add_comm,← smul_add,smul_add (1/2:ℝ),smul_add (1/2:ℝ),
    ← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul,smul_comm]

omit [DecidableEq J] in
lemma Perturb.limit (ha : Perturb τ H A) :
    Tendsto (fun n => (A n).A) atTop (𝓝 τ.A) := by
  have h : Tendsto (fun n => τ.A + step n • H) atTop (𝓝 τ.A) := by
    simpa only [zero_smul,add_zero] using (step_zero.smul_const H).const_add τ.A
  exact h.congr' (ha.mono fun _ he => he.2.symm)

lemma Perturb.quadratic_limit (ht : τ.A.PosDef) (ha : Perturb τ H A) (D : Mat J) :
    Tendsto (fun n => quadratic (A n) D) atTop (𝓝 (quadratic τ D)) := by
  have hc : ContinuousAt (Inv.inv : Mat J → Mat J) τ.A :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ht.det_pos.ne')
  have hf : Continuous (fun a : Mat J => (a*D^2).trace.re) := by fun_prop
  exact (hf.tendsto _).comp (hc.tendsto.comp ha.limit)

omit [DecidableEq J] in
lemma path_diff (τ : State J) (H K : Mat J) (n : ℕ) :
    τ.A + step n • H - (τ.A + step n • K) = step n • (H-K) := by
  rw [add_sub_add_left_eq_sub,smul_sub]

end LogRank.PPT.Linear
