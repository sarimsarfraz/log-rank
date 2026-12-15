module
public import LogRank.PPTStrip.Main
public import LogRank.PPTPower.Basic

/-! Calculus of finite matrix families on the vertical strip. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

open PPTStrip

/-- A scalar strip function, with its derivative specified at zero. -/
structure Jet (f : ℂ → ℂ) (d : ℂ) : Prop where
  entire : Differentiable ℂ f
  bounded : Bound f
  deriv : HasDerivAt f d 0

namespace Jet

lemma const (a : ℂ) : Jet (fun _ => a) 0 :=
  ⟨differentiable_const _,⟨‖a‖,fun _ _ => le_rfl⟩,hasDerivAt_const _ _⟩

lemma mul {f g : ℂ → ℂ} {d e : ℂ} (hf : Jet f d) (hg : Jet g e) :
    Jet (fun z => f z * g z) (d*g 0 + f 0*e) := by
  refine ⟨hf.entire.mul hg.entire,?_,hf.deriv.fun_mul hg.deriv⟩
  obtain ⟨M,hM⟩ := hf.bounded
  obtain ⟨N,hN⟩ := hg.bounded
  refine ⟨M*N,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM z hz) (hN z hz) (norm_nonneg _) ((norm_nonneg _).trans (hM z hz))

lemma sum {f : I → ℂ → ℂ} {d : I → ℂ} (hf : ∀ i, Jet (f i) (d i)) :
    Jet (fun z => ∑ i, f i z) (∑ i, d i) := by
  refine ⟨Differentiable.fun_sum fun i _ => (hf i).entire,?_,
    HasDerivAt.fun_sum fun i _ => (hf i).deriv⟩
  choose M hM using fun i => show ∃ M : ℝ, ∀ z, InStrip z → ‖f i z‖ ≤ M from (hf i).bounded
  exact ⟨∑ i, M i,fun z hz => (norm_sum_le _ _).trans (sum_le_sum fun i _ => hM i z hz)⟩

lemma expo (x : ℝ) : Jet (fun z => Complex.exp (z * (x:ℂ))) (x:ℂ) := by
  refine ⟨by fun_prop,⟨Real.exp |x|,fun z hz => ?_⟩,?_⟩
  · rw [Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hz.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hz.2]))
  · simpa using! ((hasDerivAt_id' (0:ℂ)).mul_const (x:ℂ)).cexp

end Jet

/-- Entrywise jets, allowing rectangular factors. -/
def Flow (F : ℂ → Matrix I J ℂ) (D : Matrix I J ℂ) : Prop :=
  ∀ i j, Jet (fun z => F z i j) (D i j)

namespace Flow

variable {F : ℂ → Matrix I J ℂ} {G : ℂ → Matrix J K ℂ}
  {D : Matrix I J ℂ} {E : Matrix J K ℂ}

omit [Fintype I] [Fintype J] in
lemma const (M : Matrix I J ℂ) : Flow (fun _ => M) 0 := fun i j => Jet.const (M i j)

omit [Fintype I] [Fintype K] in
lemma mul (hf : Flow F D) (hg : Flow G E) :
    Flow (fun z => F z * G z) (D * G 0 + F 0 * E) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← sum_add_distrib]
  exact Jet.sum fun k => (hf i k).mul (hg k j)

lemma tr {F : ℂ → Mat I} {D : Mat I} (hf : Flow F D) :
    Jet (fun z => (F z).trace) D.trace :=
  Jet.sum fun i => hf i i

omit [Fintype I] [Fintype K] in
lemma mul_const (hf : Flow F D) (M : Matrix J K ℂ) :
    Flow (fun z => F z * M) (D * M) := by
  simpa only [Matrix.mul_zero,add_zero] using hf.mul (const M)

omit [Fintype I] [Fintype K] in
lemma const_mul (M : Matrix I J ℂ) (hg : Flow G E) :
    Flow (fun z => M * G z) (M * E) := by
  simpa only [Matrix.zero_mul,zero_add] using (const M).mul hg

end Flow

end LogRank.PPT
