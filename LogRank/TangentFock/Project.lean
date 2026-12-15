module
public import LogRank.TangentFock.Cut

/-! Old variables preserve grade, new linear monomials raise it by one. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open Mono

omit [Fintype V] in
lemma mul_cut (d : I → ℕ) (j : ℕ) (X : Matrix V I ℝ) (v : V) (i : I) :
    (X * cut d j) v i = X v i * if d i = j then 1 else 0 := by
  rw [cut,Matrix.mul_diagonal]

lemma cut_old (W U : Type) [Fintype W] [Fintype U] (n j : ℕ) :
    cut Mono.deg j * old W U n = old W U n * cut Mono.deg j := by
  ext z x
  rw [old,mul_push_apply,cut,diagonal_apply,cut,Matrix.mul_diagonal]
  by_cases he : keep U x = z
  · subst z
    simp [push]
  simp [push,he,Ne.symm he]

lemma old_cut (W U : Type) [Fintype W] [Fintype U] (n j : ℕ) :
    (old W U n)ᵀ * cut Mono.deg j = cut Mono.deg j * (old W U n)ᵀ := by
  simpa only [transpose_mul,cut,diagonal_transpose] using congrArg Matrix.transpose (cut_old W U n j)

lemma cut_put (W U : Type) [Fintype W] [Fintype U] (n j : ℕ) :
    cut Mono.deg (j+1) * put W U n =
      put W U n * cut (fun i : U × Mono W n => i.2.deg) j := by
  ext z ⟨u,x⟩
  rw [mul_put,mul_cut,cut]
  by_cases hx : x.deg < n
  · rw [dite_eq_left hx,diagonal_apply]
    by_cases he : mark u x hx = z
    · subst z
      simp [put,hx]
    simp [put,hx,he,Ne.symm he]
  simp [put,hx]

lemma cut_put_zero (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    cut (Mono.deg (W := W ⊕ U) (n := n)) 0 * put W U n = 0 := by
  ext z ⟨u,x⟩
  rw [mul_put]
  split
  · rename_i hx
    by_cases he : mark u x hx = z
    · subst z
      simp [cut]
    simp [cut,Ne.symm he]
  rfl

omit [Fintype V] in
lemma grade_old (U : Type) [Fintype U] (j : ℕ) (X : Matrix (Mono W n) V ℝ) :
    grade j (old W U n * X) = old W U n * grade j X := by
  rw [grade,grade,slice,slice,← Matrix.mul_assoc,cut_old,Matrix.mul_assoc]

omit [Fintype V] in
lemma grade_put (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) :
    grade (j+1) (put W U n * R) = put W U n * part j R := by
  rw [grade,part,slice,slice,← Matrix.mul_assoc,cut_put,Matrix.mul_assoc]

omit [Fintype V] in
lemma grade_put_zero (R : Matrix (U × Mono W n) V ℝ) :
    grade 0 (put W U n * R) = 0 := by
  rw [grade,slice,← Matrix.mul_assoc,cut_put_zero,Matrix.zero_mul]

lemma old_norm (U : Type) [Fintype U] (X : Matrix (Mono W n) V ℝ) :
    fnorm (old W U n * X) = fnorm X := by rw [fnorm,hs2_left (old_gram _ _ _),fnorm]

omit [Fintype V] in
lemma grade_fresh {T : Matrix (Mono (W ⊕ U) n) V ℝ} (h : (old W U n)ᵀ * T = 0)
    (j : ℕ) : (old W U n)ᵀ * grade j T = 0 := by
  rw [grade,slice,← Matrix.mul_assoc,old_cut,Matrix.mul_assoc,h,Matrix.mul_zero]

end LogRank.TangentFock
