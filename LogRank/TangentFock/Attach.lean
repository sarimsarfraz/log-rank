module
public import LogRank.TangentFock.Columns

/-! The two cross terms commute with adjoining a fresh variable. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

def face (R : Matrix (U × I) V ℝ) (u : U) : Matrix I V ℝ :=
  Matrix.of fun i v => R (u,i) v

def bundle (f : U → Matrix I V ℝ) : Matrix (U × I) V ℝ :=
  Matrix.of fun i v => f i.1 i.2 v

omit [Fintype U] [Fintype I] [Fintype J] in
lemma bundle_right (f : U → Matrix I V ℝ) (A : Matrix V J ℝ) :
    bundle (fun u => f u * A) = bundle f * A := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma bundle_add (f g : U → Matrix I V ℝ) :
    bundle (fun u => f u + g u) = bundle f + bundle g := rfl

omit [Fintype V] in
lemma bundle_product (D : U → Matrix (Mono W a × Mono W b) V ℝ)
    (z : Mono (W ⊕ U) (a+b)) (i : V) :
    (put W U (a+b) * bundle (fun u => product W a b * D u)) z i =
      ∑ u, ∑ x : Mono W a, ∑ y : Mono W b, put W U (a+b) z (u,x.times y) * ratio x y * D u (x,y) i := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  change ∑ t, put W U (a+b) z (u,t) * (product W a b * D u) t i = _
  let A : Matrix (Mono (W ⊕ U) (a+b)) (Mono W (a+b)) ℝ :=
    Matrix.of fun w t => put W U (a+b) w (u,t)
  change (A * (product W a b * D u)) z i = _
  rw [← Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [times_col,A,of_apply]

omit [Fintype V] [Fintype I] in
theorem attach_left (X : Matrix (Mono W b) I ℝ) {R : Matrix (U × Mono W a) V ℝ}
    (hr : Short R) :
    product (W ⊕ U) a b * ((put W U a * R) ⊗ₖ (old W U b * X)) =
      put W U (a+b) * bundle (fun u => product W a b * (face R u ⊗ₖ X)) := by
  ext z ⟨v,i⟩
  rw [bundle_product,mul_kronecker_mul,← Matrix.mul_assoc,Matrix.mul_apply,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : x.deg < a
  · rw [product_left z u x y hx]
    rfl
  simp [face,hr u x v hx]

omit [Fintype V] [Fintype I] in
theorem attach_right (X : Matrix (Mono W a) I ℝ) {R : Matrix (U × Mono W b) V ℝ}
    (hr : Short R) :
    product (W ⊕ U) a b * ((old W U a * X) ⊗ₖ (put W U b * R)) =
      put W U (a+b) * bundle (fun u => product W a b * (X ⊗ₖ face R u)) := by
  ext z ⟨i,v⟩
  rw [bundle_product,mul_kronecker_mul,← Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hy : y.deg < b
  · rw [product_right z u x y hy]
    rfl
  simp [face,hr u y v hy]

end LogRank.TangentFock
