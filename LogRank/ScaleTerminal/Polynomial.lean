module
public import LogRank.ScaleTerminal.Small

/-! Real matrices acting on polynomial-valued coordinates, and pullback of a Fock test. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker

open MvPolynomial

variable {I J U V W Z : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype W] [Fintype Z]

omit [Fintype W] [Fintype I] in
lemma degree_sum (s : Finset I) (p : I → MvPolynomial W ℝ) {d : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ d) :
    (∑ i ∈ s, p i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (hp i) ih)

omit [Fintype W] [Fintype I] in
lemma degree_prod (s : Finset I) (p : I → MvPolynomial W ℝ) (d : I → ℕ)
    (hp : ∀ i, (p i).totalDegree ≤ d i) :
    (∏ i ∈ s, p i).totalDegree ≤ ∑ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hp i) ih)

def polyMap (A : Matrix V U ℝ) (p : U → MvPolynomial W ℝ) (v : V) : MvPolynomial W ℝ :=
  ∑ u, C (A v u) * p u

omit [Fintype W] [Fintype V] in
lemma polyMap_degree (A : Matrix V U ℝ) (p : U → MvPolynomial W ℝ) {d : ℕ}
    (hp : ∀ u, (p u).totalDegree ≤ d) (v : V) :
    (polyMap A p v).totalDegree ≤ d := by
  refine degree_sum _ _ fun u => (totalDegree_mul _ _).trans ?_
  simpa using hp u

omit [Fintype W] [Fintype Z] in
lemma polyMap_mul (A : Matrix Z V ℝ) (B : Matrix V U ℝ) (p : U → MvPolynomial W ℝ) :
    polyMap (A * B) p = polyMap A (polyMap B p) := by
  funext z
  simp only [polyMap,Matrix.mul_apply,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

omit [Fintype W] [Fintype V] in
lemma polyMap_add (A B : Matrix V U ℝ) (p : U → MvPolynomial W ℝ) :
    polyMap (A+B) p = polyMap A p + polyMap B p := by
  funext v
  simp only [polyMap,Matrix.add_apply,map_add,add_mul,sum_add_distrib,Pi.add_apply]

omit [Fintype W] [Fintype V] in
lemma polyMap_smul (A : Matrix V U ℝ) (r : ℝ) (p : U → MvPolynomial W ℝ) :
    polyMap (r • A) p = r • polyMap A p := by
  funext v
  simp only [polyMap,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,
    MvPolynomial.smul_eq_C_mul,Finset.mul_sum]

omit [Fintype W] [Fintype V] in
lemma polyMap_push (e : U ≃ V) (p : U → MvPolynomial W ℝ) (v : V) :
    polyMap (push e) p v = p (e.symm v) := by
  simp [polyMap,push,← e.eq_symm_apply]

omit [Fintype W] in
lemma polyMap_tensor [DecidableEq I] {S T : I → Type} [∀ i, Fintype (S i)]
    (A : ∀ i, Matrix (T i) (S i) ℝ) (p : ∀ i, S i → MvPolynomial W ℝ) :
    polyMap (tensorMap A) (product p) = product (fun i => polyMap (A i) (p i)) := by
  funext x
  simp only [product,polyMap,tensorMap,of_apply,map_prod]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

def pair (A : Matrix V U ℝ) (p : U → MvPolynomial W ℝ) (q : V → MvPolynomial W ℝ) : ℝ :=
  ∑ u, ∑ v, A v u * ScaleFock.inner (p u) (q v)

lemma pair_left (A : Matrix V U ℝ) (B : Matrix U I ℝ)
    (p : I → MvPolynomial W ℝ) (q : V → MvPolynomial W ℝ) :
    pair A (polyMap B p) q = pair (A * B) p q := by
  simp only [pair,polyMap,inner_sum_left,inner_scale_left,Matrix.mul_apply,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  conv_lhs =>
    enter [2,u]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma pair_right (A : Matrix V U ℝ) (B : Matrix V J ℝ)
    (p : U → MvPolynomial W ℝ) (q : J → MvPolynomial W ℝ) :
    pair A p (polyMap B q) = pair (Bᵀ * A) p q := by
  simp only [pair,polyMap,inner_sum_right,inner_scale_right,Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum,Finset.sum_mul,mul_assoc]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end LogRank.ScaleTerminal
