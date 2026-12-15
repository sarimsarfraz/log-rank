module
public import LogRank.TangentFock.Axes
public import LogRank.TangentFock.Product

/-! Multiplication table on old and fresh inputs. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open Mono

omit [Fintype I] in
lemma cols_old (T : Matrix I (Mono (W ⊕ U) a × Mono (W ⊕ U) b) ℝ)
    (i : I) (x : Mono W a) (y : Mono W b) :
    (T * (old W U a ⊗ₖ old W U b)) i (x,y) = T i (keep U x,keep U y) := by
  simp [Matrix.mul_apply,old,push,Fintype.sum_prod_type,mul_ite]

omit [Fintype I] in
lemma cols_left (T : Matrix I (Mono (W ⊕ U) a × Mono (W ⊕ U) b) ℝ)
    (i : I) (u : U) (x : Mono W a) (y : Mono W b) (hx : x.deg < a) :
    (T * (put W U a ⊗ₖ old W U b)) i ((u,x),y) = T i (mark u x hx,keep U y) := by
  simp [Matrix.mul_apply,put,hx,old,push,Fintype.sum_prod_type,mul_ite]

omit [Fintype I] in
lemma cols_right (T : Matrix I (Mono (W ⊕ U) a × Mono (W ⊕ U) b) ℝ)
    (i : I) (u : U) (x : Mono W a) (y : Mono W b) (hy : y.deg < b) :
    (T * (old W U a ⊗ₖ put W U b)) i (x,(u,y)) = T i (keep U x,mark u y hy) := by
  simp [Matrix.mul_apply,put,hy,old,push,Fintype.sum_prod_type,mul_ite]

omit [Fintype I] in
lemma cols_both (T : Matrix I (Mono (W ⊕ U) a × Mono (W ⊕ U) b) ℝ)
    (i : I) (u v : U) (x : Mono W a) (y : Mono W b) :
    (T * (put W U a ⊗ₖ put W U b)) i ((u,x),(v,y)) =
      if hx : x.deg < a then
        if hy : y.deg < b then T i (mark u x hx,mark v y hy) else 0
      else 0 := by
  by_cases hx : x.deg < a <;> by_cases hy : y.deg < b <;>
    simp [Matrix.mul_apply,put,hx,hy,Fintype.sum_prod_type,mul_ite]

lemma product_old (W U : Type) [Fintype W] [Fintype U] (a b : ℕ) :
    product (W ⊕ U) a b * (old W U a ⊗ₖ old W U b) = old W U (a+b) * product W a b := by
  ext z ⟨x,y⟩
  rw [cols_old,product_entry,times_col,times_keep]
  simp [ratio,times_keep,old,push,ite_mul]

lemma product_left (z : Mono (W ⊕ U) (a+b)) (u : U) (x : Mono W a) (y : Mono W b)
    (hx : x.deg < a) :
    (product (W ⊕ U) a b * (put W U a ⊗ₖ old W U b)) z ((u,x),y) =
      put W U (a+b) z (u,x.times y) * ratio x y := by
  have h : (x.times y).deg < a+b := by
    rw [deg_times]
    exact Nat.add_lt_add_of_lt_of_le hx y.le
  rw [cols_left _ _ _ _ _ hx,product_entry,times_left u x y hx h]
  simp [put,show x.deg + y.deg < a+b from by simpa only [deg_times] using h,ratio,times_left u x y hx h,ite_mul]

lemma product_right (z : Mono (W ⊕ U) (a+b)) (u : U) (x : Mono W a) (y : Mono W b)
    (hy : y.deg < b) :
    (product (W ⊕ U) a b * (old W U a ⊗ₖ put W U b)) z (x,(u,y)) =
      put W U (a+b) z (u,x.times y) * ratio x y := by
  have h : (x.times y).deg < a+b := by
    rw [deg_times]
    exact Nat.add_lt_add_of_le_of_lt x.le hy
  rw [cols_right _ _ _ _ _ hy,product_entry,times_right u x y hy h]
  simp [put,show x.deg + y.deg < a+b from by simpa only [deg_times] using h,ratio,times_right u x y hy h,ite_mul]

lemma product_both (W U : Type) [Fintype W] [Fintype U] (a b : ℕ) :
    (old W U (a+b))ᵀ * product (W ⊕ U) a b * (put W U a ⊗ₖ put W U b) = 0 := by
  ext z ⟨⟨u,x⟩,v,y⟩
  rw [cols_both]
  split
  · rename_i hx
    split
    · rename_i hy
      rw [times_col]
      simp [old,push,Ne.symm (times_ne u v x y hx hy z)]
    rfl
  rfl

end LogRank.TangentFock
