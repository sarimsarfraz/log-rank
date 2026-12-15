module
public import LogRank.ScaleTerminal.Polynomial

/-! A linear image of a word in the smaller collection. Its index type may be empty. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


structure Piece {X : Type} (G : Collection X) (U : Type) where
  I : Type
  fi : Fintype I
  di : DecidableEq I
  a : I → G.L
  A : Matrix U (∀ i, G.U (a i)) ℝ

attribute [instance] Piece.fi Piece.di

namespace Piece
variable {X U V W : Type} {G : Collection X}

def size (p : Piece G U) := G.budget p.a

def eval (p : Piece G U) (x : X) : U → ℝ :=
  p.A *ᵥ product (fun i => G.u (p.a i) x)

def poly (p : Piece G U) (P : G.Form W) : U → MvPolynomial W ℝ :=
  polyMap p.A (product (fun i => P (p.a i)))

lemma degree (p : Piece G U) {P : G.Form W}
    (h : ∀ i z, (P i z).totalDegree ≤ G.weight i) (u : U) :
    (p.poly P u).totalDegree ≤ p.size := by
  unfold poly size Collection.budget
  apply polyMap_degree
  intro z
  exact degree_prod univ (fun i => P (p.a i) (z i)) (fun i => G.weight (p.a i))
    (fun i => h (p.a i) (z i))

def post [Fintype U] (p : Piece G U) (B : Matrix V U ℝ) : Piece G V :=
  ⟨p.I,p.fi,p.di,p.a,B * p.A⟩

lemma size_post [Fintype U] (p : Piece G U) (B : Matrix V U ℝ) :
    (p.post B).size = p.size := rfl

lemma eval_post [Fintype U] (p : Piece G U) (B : Matrix V U ℝ) (x : X) :
    (p.post B).eval x = B *ᵥ p.eval x := (mulVec_mulVec _ _ _).symm

lemma poly_post [Fintype U] (p : Piece G U) (B : Matrix V U ℝ) (P : G.Form W) :
    (p.post B).poly P = polyMap B (p.poly P) :=
  polyMap_mul B p.A _

lemma op_post [Fintype U] [Fintype V] {p : Piece G U} {B : Matrix V U ℝ} {R : ℝ}
    (hp : Op p.A 1) (hb : Op B R) : Op (p.post B).A R :=
  hb.on_right hp

def leaf (G : Collection X) (i : G.L) : Piece G (G.U i) :=
  ⟨Unit,inferInstance,inferInstance,fun _ => i,push (Equiv.funUnique Unit (G.U i))⟩

lemma size_leaf (i : G.L) : (leaf G i).size = G.weight i := by
  change (∑ _ : Unit, G.weight i) = G.weight i
  exact Fintype.sum_unique _

lemma eval_leaf (i : G.L) (x : X) : (leaf G i).eval x = G.u i x := by
  funext z
  change (push (Equiv.funUnique Unit (G.U i)) *ᵥ product (fun _ : Unit => G.u i x)) z = _
  rw [push_apply,product,Fintype.prod_unique]
  rfl

lemma op_leaf (i : G.L) : Op (leaf G i).A 1 :=
  Op.push (Equiv.funUnique Unit (G.U i)).injective

def fixed (G : Collection X) (v : U → ℝ) : Piece G U :=
  ⟨Empty,inferInstance,inferInstance,Empty.elim,vecMulVec v (fun _ => 1)⟩

lemma size_fixed (v : U → ℝ) : (fixed G v).size = 0 := by
  simp [size,Collection.budget,fixed]

lemma eval_fixed (v : U → ℝ) (x : X) : (fixed G v).eval x = v := by
  change vecMulVec v (fun _ : ∀ i : Empty, G.U (Empty.elim i) => 1) *ᵥ
    product (fun i : Empty => G.u (Empty.elim i) x) = v
  rw [outer_apply]
  simp [product,dotProduct]

lemma poly_zero (P : G.Form W) : (fixed G (0 : U → ℝ)).poly P = 0 := by
  funext u
  simp [poly,fixed,polyMap]

lemma op_fixed [Fintype U] {v : U → ℝ} (hv : vnorm v ≤ 1) :
    Op (fixed G v).A 1 := by
  change Op (vecMulVec v (fun _ : ∀ i : Empty, G.U (Empty.elim i) => 1)) 1
  refine (Op.outer hv (D := 1) ?_).mono (by norm_num)
  simp [vnorm,dotProduct]

lemma bounded [Fintype X] [Fintype U] {μ : Law X} {T D B : ℝ} {n : ℕ}
    {p : Piece G U} (hg : G.Valid μ T n D) (hp : Op p.A B) : Bdd μ p.eval B := by
  intro x hx
  exact (hp.eval (product_unit (fun i => hg.unit (p.a i) x hx))).trans (mul_one _).le

end Piece
end LogRank.ScaleTerminal
