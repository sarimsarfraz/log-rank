module
public import LogRank.StretchedSpec

/-!
# Translation signs on integer boxes

A value of f outside the sumset is irrelevant to the matrix. The
extension theorem identifies an interior with a submatrix of an
addition matrix without increasing the real rank.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open scoped Classical

variable {ι : Type}

abbrev Box (n : ι → ℕ) := ∀ i, Fin (n i)

def point {n : ι → ℕ} (x : Box n) : ι → ℤ := fun i => (x i).val

def inside {n : ι → ℕ} (a : ℕ) (x : Box n) : Prop :=
  ∀ i, a ≤ (x i).val ∧ (x i).val + a < n i

def matrix (n m : ι → ℕ) (f : (ι → ℤ) → Bool) : Matrix (Box n) (Box m) ℝ :=
  Matrix.of fun x y => sign (f (point x + point y))

def Long (r : ℕ) (n m : ι → ℕ) : Prop :=
  ∀ i, 100 * (r+1)^2 ≤ n i ∧ 100 * (r+1)^2 ≤ m i

def Admissible (C r : ℕ) (n m : ι → ℕ) : Prop :=
  ∀ i, (100 * (r+1)^2 ≤ n i ∧ 100 * (r+1)^2 ≤ m i) ∨
    (n i ≤ (2*r)^C ∧ m i ≤ (2*r)^C)

def InteriorExtension : Prop :=
  ∀ (ι : Type) [Fintype ι] (n m : ι → ℕ) (f : (ι → ℤ) → Bool) (r : ℕ),
    (matrix n m f).rank ≤ r → Long r n m →
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (φ : (ι → ℤ) →+ G) (g : G → Bool),
      Fintype.card G ≤ 2^r ∧ (additionMatrix g).rank ≤ r ∧
        ∀ x : Box n, inside (4 * (r+1)^2) x → ∀ y : Box m, inside (4 * (r+1)^2) y →
          g (φ (point x + point y)) = f (point x + point y)

def cost (C d r : ℕ) : ℝ :=
  (100 + 4 * (C:ℝ)) * d * Real.log (2 * (r:ℝ)) + 2 * stretchedCost r

def BoxStretched : Prop :=
  ∀ (C : ℕ) (ι : Type) [Fintype ι] (n m : ι → ℕ) (f : (ι → ℤ) → Bool),
    Admissible C (matrix n m f).rank n m →
      ∃ k : ℕ, Protocol (fun x : Box n => fun y : Box m => f (point x + point y)) k ∧
        (k:ℝ) ≤ cost C (Fintype.card ι) (matrix n m f).rank

def SquareBoxStretched : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ι → ℕ) (f : (ι → ℤ) → Bool),
    ∃ k : ℕ, Protocol (fun x y : Box n => f (point x + point y)) k ∧
      (k:ℝ) ≤ cost 9 (Fintype.card ι) (matrix n n f).rank

def HankelStretched : Prop :=
  ∀ (n : ℕ) (f : ℕ → Bool),
    ∃ k : ℕ, Protocol (fun x y : Fin n => f (x.val + y.val)) k ∧
      (k:ℝ) ≤ cost 9 1 (Matrix.of fun x y : Fin n => sign (f (x.val + y.val))).rank

def ToeplitzStretched : Prop :=
  ∀ (n : ℕ) (f : ℤ → Bool),
    ∃ k : ℕ, Protocol (fun x y : Fin n => f ((x.val:ℤ) - y.val)) k ∧
      (k:ℝ) ≤ cost 9 1 (Matrix.of fun x y : Fin n => sign (f ((x.val:ℤ) - y.val))).rank

end LogRank.Flat
