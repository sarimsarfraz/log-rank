module
public import LogRank.PPTWedge.AsymSpec

/-! A single overlap between two subcolumns lower bounds the product acceptance. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Asym

variable {A B H S : Type}
variable {D I J : Type} [Fintype D] [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]

lemma atom_entry (L : Matrix D A ℂ) (hl : Lᴴ * L = 1) (a : A) (i j : D) :
    (push L hl (atom a)).A i j = L i a * conj (L j a) := by
  simp [push, atom, ket, Matrix.mul_apply, vecMulVec_apply, ite_mul, mul_ite,
    apply_ite (star : ℂ → ℂ)]

def column (L : Matrix (D × I) A ℂ) (a : A) : Matrix D I ℂ := Matrix.of fun p t => L (p,t) a

lemma column_marginal (L : Matrix (D × I) A ℂ) (hl : Lᴴ * L = 1) (a : A) :
    (push L hl (atom a)).leftMarg.A = column L a * (column L a)ᴴ := by
  ext i j
  simp only [State.leftMarg_apply, atom_entry, Matrix.mul_apply, column, conjTranspose_apply, of_apply,
    Complex.star_def]

lemma gram_score (U : Matrix D I ℂ) (V : Matrix D J ℂ) :
    (U * Uᴴ * (V * Vᴴ)).trace.re = mass (Vᴴ * U) := by
  rw [mass, hs, conjTranspose_mul, conjTranspose_conjTranspose,
    trace_mul_cycle U Uᴴ (V * Vᴴ), trace_mul_cycle (V * Vᴴ) U Uᴴ]
  simp only [Matrix.mul_assoc]

lemma atom_bound [DecidableEq D] [DecidableEq I] [DecidableEq J] (L : Matrix (D × I) A ℂ)
    (R : Matrix (D × J) B ℂ) (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) (a : A) (b : B)
    (t : I) (u : J) :
    (1 + ‖∑ p, conj (R (p,u) b) * L (p,t) a‖ ^ 2) / 2 ≤ score (effect L R) (atom a) (atom b) := by
  rw [effect_score L R hl hr, column_marginal, column_marginal, gram_score, mass_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add_right
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, ‖((column R b)ᴴ * column L a) j i‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ t))
  exact single_le_sum (f := fun j => ‖((column R b)ᴴ * column L a) j t‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ u)

end Asym
end LogRank.PPT.Wedge
