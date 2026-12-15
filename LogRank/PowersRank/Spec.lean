module

public import LogRank.PowersEntropy.Spec
public import LogRank.Fractional.Linear

/-!
# Matrix tensor ranks and the row regularization transfer
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRank
open Entropy PowersEntropy Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Rows of the matrix of degree m are all m-fold tensor powers of
the original rows. Columns allow arbitrary repetitions. -/
def rowPower (M : Matrix X Y ℝ) (m : ℕ) : Matrix X (Fin m → Y) ℝ :=
  Matrix.of fun x a => ∏ i, M x (a i)

def degree (M : Matrix X Y ℝ) (m : ℕ) :=
  min (rowPower M m).rank (rowPower Mᵀ m).rank

/-- Regularize a matrix with no heavy half-rank restriction on rows.
The conclusion holds simultaneously at all positive tensor powers
and at degree zero. -/
def RowAdapter : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (p : Law X) {K : ℝ},
    16 ≤ M.rank → 10^12 ≤ K →
    (∀ x y, M x y = -1 ∨ M x y = 0 ∨ M x y = 1) →
    (∀ S : Finset X, exp (-100*K*log (M.rank:ℝ)) ≤ p.prob (· ∈ S) →
      M.rank < 2 * rankOn M S univ) →
    ∃ r : ℕ, M.rank ≤ 3*r ∧ r ≤ M.rank ∧
      ∃ e : Ensemble X (Fin r), e.Isotropic 4 ∧ e.Cap 100 (10^8)⁻¹ K ∧
        ∀ m : ℕ, (e.ρ m).A.rank ≤ (rowPower M m).rank

end LogRank.PowersRank
