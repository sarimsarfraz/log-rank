module
public import LogRank.PPTWedge.Score
public import LogRank.PPTWedge.Operator

/-!
# The first two registers of a mixed state

The column index of a density factor and the trailing registers index a
positive mixture of reductions of antisymmetric triples.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {A B H I : Type}

abbrev TripleWith (H I : Type) := (H × H) × (H × I)

def part (U : Matrix (TripleWith H I) A ℂ) (r : I × A) : Matrix (H × H) H ℂ :=
  Matrix.of fun p k => U (p, k, r.1) r.2

def AltColumns (U : Matrix (TripleWith H I) A ℂ) : Prop := ∀ r, Alt (part U r)

variable [Fintype A] [Fintype H] [Fintype I]

omit [Fintype H] [Fintype I] in
lemma AltColumns.mul {U : Matrix (TripleWith H I) A ℂ} (hu : AltColumns U)
    (V : Matrix A B ℂ) : AltColumns (U * V) := by
  rintro ⟨d,c⟩
  constructor
  · intro i j k
    simp only [part, of_apply, Matrix.mul_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => (congrArg (· * V a c) ((hu (d,a)).left i j k)).trans
      (neg_mul _ _)
  · intro i j k
    simp only [part, of_apply, Matrix.mul_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => (congrArg (· * V a c) ((hu (d,a)).right i j k)).trans
      (neg_mul _ _)

lemma marginal_eq (ρ : State (TripleWith H I)) (U : Matrix (TripleWith H I) A ℂ)
    (hρ : ρ.A = U * Uᴴ) : ρ.leftMarg.A = ∑ r, part U r * (part U r)ᴴ := by
  ext p q
  rw [State.leftMarg_apply, Fintype.sum_prod_type]
  simp only [hρ, Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, part, of_apply]
  conv_rhs => rw [sum_comm]
  simp only [Fintype.sum_prod_type]

variable [DecidableEq A] [DecidableEq H]

lemma marginal_bound (L : Matrix (TripleWith H I) A ℂ) (hl : Lᴴ * L = 1)
    (ha : AltColumns L) (ρ : State A) :
    (1 - (3 : ℝ) • (push L hl ρ).leftMarg.A).PosSemidef :=
  mixture _ (ha.mul ρ.factor) _ (marginal_eq _ _ (push_factor _ _ _))

end LogRank.PPT.Wedge
