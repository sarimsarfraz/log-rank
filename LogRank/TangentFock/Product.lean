module
public import LogRank.TangentFock.Basis
public import LogRank.TangentResidual.Energy

/-! Normalized coefficient multiplication intertwines the original symmetric product. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open TangentAlgebra

def ratio (x : Mono W a) (y : Mono W b) : ℝ :=
  (x.times y).weight / (x.weight * y.weight)

/-- The product of two normalized monomials is a scalar times their sum of exponents. -/
def product (W : Type) [Fintype W] (a b : ℕ) :
    Matrix (Mono W (a+b)) (Mono W a × Mono W b) ℝ :=
  push (fun p => Mono.times p.1 p.2) * diagonal (fun p => ratio p.1 p.2)

lemma product_entry (x : Mono W a) (y : Mono W b) (z : Mono W (a+b)) :
    product W a b z (x,y) = if x.times y = z then ratio x y else 0 := by
  rw [product,Matrix.mul_diagonal]
  simp [push,ite_mul,eq_comm]

omit [Fintype I] in
lemma times_col (T : Matrix I (Mono W (a+b)) ℝ) (x : Mono W a) (y : Mono W b) (i : I) :
    (T * product W a b) i (x,y) = T i (x.times y) * ratio x y := by
  rw [product,← Matrix.mul_assoc,Matrix.mul_diagonal,mul_push_apply]

lemma word_times (x : Mono W a) (y : Mono W b) :
    ScaleAlgebra.mul W a b *ᵥ prodVec ((basis W a).col x) ((basis W b).col y) =
      ratio x y • (basis W (a+b)).col (x.times y) := by
  rw [basis_col,basis_col,basis_col,prodVec_scale,mulVec_smul,word_mul,smul_smul]
  have he : counts (Fin.append x.word y.word) = counts (x.times y).word := by
    rw [counts_append,x.word_counts,y.word_counts,Mono.word_counts,Mono.exp_times]
  rw [word_eq he]
  congr 1
  unfold ratio
  have hp := (x.times y).weight_pos
  rw [div_eq_mul_inv,mul_inv]
  ring_nf
  field_simp

theorem intertwine (W : Type) [Fintype W] (a b : ℕ) :
    ScaleAlgebra.mul W a b * (basis W a ⊗ₖ basis W b) = basis W (a+b) * product W a b := by
  ext i ⟨x,y⟩
  rw [times_col]
  exact (congrFun (word_times x y) i).trans (mul_comm _ _)

end LogRank.TangentFock
