module

public import LogRank.ScaleFock.Products

/-!
# The Fock model in the graded symmetric tensor algebra
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {I W : Type} [Fintype W]

/-- Terms through degree `n`. -/
def through (n : ℕ) (p : MvPolynomial W ℝ) :=
  ∑ e ∈ p.support with (e.sum fun _ k => k) ≤ n, monomial e (p.coeff e)

omit [Fintype W] in
lemma through_eq {n : ℕ} {p : MvPolynomial W ℝ} (h : p.totalDegree ≤ n) :
    through n p = p := by
  rw [through,filter_eq_self.mpr (fun _ he => (le_totalDegree he).trans h)]
  exact p.as_sum.symm

lemma through_exists (n : ℕ) (p : MvPolynomial W ℝ) :
    ∃ v, Represents n (through n p) v :=
  Represents.sum _ _ (fun e he => Represents.term e (p.coeff e) (mem_filter.mp he).2)

/-- Each column records the polynomial through degree `n` as a symmetric
coefficient array. All Gram entries are independent of the chosen ordering
of the monomial factors. -/
def embed (n : ℕ) (p : I → MvPolynomial W ℝ) : Matrix (Graded W n) I ℝ :=
  Matrix.of fun x i => (through_exists n (p i)).choose x

lemma embed_rep (n : ℕ) (p : I → MvPolynomial W ℝ) (i : I) :
    Represents n (through n (p i)) ((embed n p).col i) :=
  (through_exists n (p i)).choose_spec

theorem embed_symmetric (n : ℕ) (p : I → MvPolynomial W ℝ) :
    Symmetric (embed n p) := fun d x σ i => (embed_rep n p i).invariant d x σ

lemma embed_member (n : ℕ) (p : I → MvPolynomial W ℝ)
    (h : ∀ i, (p i).totalDegree ≤ n) (i : I) :
    Represents n (p i) ((embed n p).col i) := by
  simpa only [through_eq (h i)] using embed_rep n p i

theorem embed_gram (n : ℕ) (p : I → MvPolynomial W ℝ)
    (h : ∀ i, (p i).totalDegree ≤ n) (i j : I) :
    ((embed n p)ᵀ * embed n p) i j = inner (p i) (p j) :=
  (embed_member n p h i).pairing (embed_member n p h j)

lemma square_member (n : ℕ) (p : I → MvPolynomial W ℝ)
    (h : ∀ i, (p i).totalDegree ≤ n) (i : I × I) :
    Represents (n+n) (p i.1 * p i.2) ((square (embed n p)).col i) :=
  (embed_member n p h i.1).multiply (embed_member n p h i.2)

theorem square_gram (n : ℕ) (p : I → MvPolynomial W ℝ)
    (h : ∀ i, (p i).totalDegree ≤ n) (i j : I × I) :
    ((square (embed n p))ᵀ * square (embed n p)) i j =
      inner (p i.1 * p i.2) (p j.1 * p j.2) :=
  (square_member n p h i).pairing (square_member n p h j)

#print axioms embed_symmetric
#print axioms embed_gram
#print axioms square_gram

end LogRank.ScaleFock
