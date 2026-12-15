module
public import LogRank.PPTWedge.Swap
public import LogRank.PPTEntropy.Factor

/-! The swap identity for arbitrary mixed states under local isometries. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {D I J A B : Type} [Fintype D] [Fintype I] [Fintype J] [Fintype A] [Fintype B]

def push [DecidableEq A] (L : Matrix D A ℂ) (hl : Lᴴ * L = 1) (α : State A) : State D where
  A := L * α.A * Lᴴ
  psd := α.psd.mul_mul_conjTranspose_same L
  tr := by rw [trace_mul_cycle, hl, Matrix.one_mul, α.tr]

lemma push_factor [DecidableEq A] (L : Matrix D A ℂ) (hl : Lᴴ * L = 1) (α : State A) :
    (push L hl α).A = (L * α.factor) * (L * α.factor)ᴴ := by
  change L * α.A * Lᴴ = _
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L α.factor, α.factor_right]

lemma compressed_trace (P : Mat I) (L : Matrix I A ℂ) (G : Mat A) :
    (Lᴴ * P * L * G).trace = (P * (L * G * Lᴴ)).trace := by
  rw [Matrix.mul_assoc Lᴴ, Matrix.mul_assoc Lᴴ, trace_mul_comm Lᴴ]
  simp only [Matrix.mul_assoc]

variable [DecidableEq D] [DecidableEq I] [DecidableEq J]

lemma exchange_trace (α : State (D × I)) (β : State (D × J)) :
    (exchange D I J * (α.A ⊗ₖ β.A)).trace = (α.leftMarg.A * β.leftMarg.A).trace := by
  rw [trace_mul_comm α.leftMarg.A, trace, trace, Fintype.sum_prod_type]
  simp only [diag_apply, exchange_mul, Fintype.sum_prod_type, cross, kronecker_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, State.leftMarg_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_comm, Finset.mul_sum]

lemma even_trace (α : State (D × I)) (β : State (D × J)) :
    (evenPart D I J * (α.A ⊗ₖ β.A)).trace.re =
      (1 + (α.leftMarg.A * β.leftMarg.A).trace.re) / 2 := by
  rw [evenPart, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, trace_smul, trace_add, exchange_trace,
    trace_kronecker, α.tr, β.tr, one_mul, Complex.smul_re, Complex.add_re, Complex.one_re,
    smul_eq_mul]
  ring

variable [DecidableEq A] [DecidableEq B]

lemma effect_score (L : Matrix (D × I) A ℂ) (R : Matrix (D × J) B ℂ)
    (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) (α : State A) (β : State B) :
    score (effect L R) α β =
      (1 + ((push L hl α).leftMarg.A * (push R hr β).leftMarg.A).trace.re) / 2 := by
  rw [score, effect, compressed_trace, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  exact even_trace (push L hl α) (push R hr β)

omit [DecidableEq I] [DecidableEq J] in
lemma overlap (α β : State D) (h : (1 - (3 : ℝ) • α.A).PosSemidef) :
    (α.A * β.A).trace.re ≤ 1 / 3 := by
  have ht := (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same β.factor).trace_nonneg).1
  rw [trace_mul_cycle, β.factor_right, trace_mul_comm, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, trace_sub, β.tr, trace_smul, Complex.sub_re, Complex.one_re,
    Complex.smul_re, smul_eq_mul] at ht
  linarith

lemma product_bound (L : Matrix (D × I) A ℂ) (R : Matrix (D × J) B ℂ)
    (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) (α : State A) (β : State B)
    (h : (1 - (3 : ℝ) • (push L hl α).leftMarg.A).PosSemidef) :
    score (effect L R) α β ≤ 2 / 3 := by
  rw [effect_score L R hl hr]
  linarith [overlap _ (push R hr β).leftMarg h]

end LogRank.PPT.Wedge
