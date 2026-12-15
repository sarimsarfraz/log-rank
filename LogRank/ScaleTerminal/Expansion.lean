module
public import LogRank.ScaleTerminal.Compare

/-! Finite sums of words in the smaller collection. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {I J U V X W : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype X] [Fintype W] {G : Collection X}

lemma product_sum [DecidableEq I] {R : Type} [CommSemiring R]
    {U T : I → Type} [∀ i, Fintype (T i)] (p : ∀ i, T i → U i → R) :
    product (fun i => ∑ t, p i t) =
      ∑ t : ∀ i, T i, product (fun i => p i (t i)) := by
  funext x
  simp only [product,Finset.sum_apply]
  exact Fintype.prod_sum (fun i t => p i t (x i))

lemma pair_sum_left (A : Matrix V U ℝ) (p : I → U → MvPolynomial W ℝ)
    (q : V → MvPolynomial W ℝ) :
    pair A (∑ i, p i) q = ∑ i, pair A (p i) q := by
  simp only [pair,Finset.sum_apply,inner_sum_left,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma pair_sum_right (A : Matrix V U ℝ) (p : U → MvPolynomial W ℝ)
    (q : J → V → MvPolynomial W ℝ) :
    pair A p (∑ j, q j) = ∑ j, pair A p (q j) := by
  simp only [pair,Finset.sum_apply,inner_sum_right,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

structure Expansion {X : Type} (G : Collection X) (U : Type) where
  T : Type
  ft : Fintype T
  term : T → Piece G U

attribute [instance] Expansion.ft

namespace Expansion
variable (a : Expansion G U)

def eval (x : X) : U → ℝ := ∑ t, (a.term t).eval x

def poly (P : G.Form W) : U → MvPolynomial W ℝ := ∑ t, (a.term t).poly P

structure Valid (d : ℕ) (C B : ℝ) : Prop where
  count : (Fintype.card a.T:ℝ) ≤ C
  size : ∀ t, (a.term t).size ≤ d
  op : ∀ t, Op (a.term t).A B

omit [Fintype W] [Fintype U] [Fintype X] in
lemma degree {P : G.Form W} {d : ℕ} (hs : ∀ t, (a.term t).size ≤ d)
    (h : ∀ i z, (P i z).totalDegree ≤ G.weight i) (u : U) :
    (a.poly P u).totalDegree ≤ d := by
  rw [poly, Finset.sum_apply]
  exact degree_sum _ _ fun t => ((a.term t).degree h u).trans (hs t)

variable {a} {μ : Law X} {D T B C : ℝ} {n d : ℕ}

lemma Valid.bdd (ha : a.Valid d C B) (hg : G.Valid μ T n D) (hB : 1 ≤ B) :
    Bdd μ a.eval (C*B) := by
  intro x hx
  refine (vnorm_sum _ _).trans ((sum_le_sum fun t _ =>
    Piece.bounded hg (ha.op t) x hx).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha.count (zero_le_one.trans hB)

section Mixed
variable [DecidableEq I] [DecidableEq J] {U : I → Type} {V : J → Type}
  [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]
  (a : ∀ i, Expansion G (U i)) (b : ∀ j, Expansion G (V j))
  (A : Matrix (∀ j, V j) (∀ i, U i) ℝ)

lemma actual_eq (μ : Law X) :
    actualTest μ A (fun i => (a i).eval) (fun j => (b j).eval) =
      ∑ s : ∀ i, (a i).T, ∑ t : ∀ j, (b j).T,
        actualTest μ A (fun i => ((a i).term (s i)).eval)
          (fun j => ((b j).term (t j)).eval) := by
  simp only [actualTest,eval,product_sum,Matrix.mulVec_sum,dotProduct_sum,sum_dotProduct,
    Law.E_sum]

omit [Fintype X] in
lemma formal_eq (P : G.Form W) :
    formalTest A (fun i => (a i).poly P) (fun j => (b j).poly P) =
      ∑ s : ∀ i, (a i).T, ∑ t : ∀ j, (b j).T,
        formalTest A (fun i => ((a i).term (s i)).poly P)
          (fun j => ((b j).term (t j)).poly P) := by
  change pair A (product (fun i => (a i).poly P)) (product (fun j => (b j).poly P)) = _
  rw [show product (fun i => (a i).poly P) = _ from
      product_sum (fun i t => ((a i).term t).poly P),
    show product (fun j => (b j).poly P) = _ from
      product_sum (fun j t => ((b j).term t).poly P),pair_sum_left]
  simp only [pair_sum_right]
  rfl

end Mixed
end Expansion
end LogRank.ScaleTerminal
