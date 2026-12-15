module
public import LogRank.PPTPower.Flow
public import LogRank.PPTPower.Power

/-! Derivatives and boundedness of all powers needed in the strip. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

namespace Flow

omit [Fintype I] in
lemma diagonal {f : ℂ → I → ℂ} {d : I → ℂ} (h : ∀ i, Jet (fun z => f z i) (d i)) :
    Flow (fun z => Matrix.diagonal (f z)) (Matrix.diagonal d) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact h _
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact Jet.const _

end Flow

namespace State
variable (G : State I)

lemma analytic : Flow G.cp G.logM := by
  unfold cp logM op
  exact (Flow.const_mul G.basisM (Flow.diagonal fun i =>
    Jet.expo (Real.log (G.eig i)))).mul_const G.basisMᴴ

lemma inverse : Flow (fun z => G.cp (-z)) (-G.logM) := by
  have h : Flow (fun z => G.op fun t => Complex.exp (z * ((-Real.log t : ℝ):ℂ)))
      (G.op fun t => ((-Real.log t : ℝ):ℂ)) := by
    unfold op
    exact (Flow.const_mul G.basisM (Flow.diagonal fun i =>
      Jet.expo (-Real.log (G.eig i)))).mul_const G.basisMᴴ
  have he : (G.op fun t => ((-Real.log t : ℝ):ℂ)) = -G.logM := by
    simp only [op,logM,Complex.ofReal_neg,← diagonal_neg,Matrix.mul_neg,Matrix.neg_mul]
  rw [he] at h
  simpa only [cp,neg_mul,mul_neg,Complex.ofReal_neg] using h

lemma split (hp : G.A.PosDef) (z : ℂ) : G.cp (1-z) = G.A * G.cp (-z) := by
  rw [← G.cp_one hp,G.cp_add,sub_eq_add_neg]

lemma shifted (hp : G.A.PosDef) :
    Flow (fun z => G.cp (1-z)) (-(G.A*G.logM)) := by
  simpa only [G.split hp,Matrix.mul_neg] using Flow.const_mul G.A G.inverse

end State

end LogRank.PPT
