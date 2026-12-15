module
public import LogRank.TangentFock.Marks

/-! Fresh-degree zero and one as orthogonal row maps. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open Mono

def old (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    Matrix (Mono (W ⊕ U) n) (Mono W n) ℝ := push (keep U)

/-- Adjoin the fresh linear monomial in the given mark, dropping terms above the cap. -/
def put (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    Matrix (Mono (W ⊕ U) n) (U × Mono W n) ℝ :=
  Matrix.of fun z p => if h : p.2.deg < n then (if mark p.1 p.2 h = z then 1 else 0) else 0

def Short (R : Matrix (U × Mono W n) V ℝ) : Prop :=
  ∀ u x v, ¬ x.deg < n → R (u,x) v = 0

lemma old_gram (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    (old W U n)ᵀ * old W U n = 1 := push_gram (keep_inj U)

omit [Fintype I] in
lemma mul_put (T : Matrix I (Mono (W ⊕ U) n) ℝ) (i : I) (u : U) (x : Mono W n) :
    (T * put W U n) i (u,x) = if h : x.deg < n then T i (mark u x h) else 0 := by
  by_cases h : x.deg < n <;> simp [Matrix.mul_apply,put,h]

lemma old_put (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    (old W U n)ᵀ * put W U n = 0 := by
  ext y ⟨u,x⟩
  rw [mul_put]
  split
  · rename_i h
    simp [old,push,(mark_ne y u x h).symm]
  rfl

lemma gram_entry (u v : U) (x y : Mono W n) :
    ((put W U n)ᵀ * put W U n) (u,x) (v,y) =
      if y.deg < n then (1 : Mat (U × Mono W n)) (u,x) (v,y) else 0 := by
  rw [mul_put]
  by_cases hy : y.deg < n
  · rw [dite_eq_left hy,ite_eq_left hy,transpose_apply,Matrix.one_apply]
    by_cases hx : x.deg < n
    · simp only [put,of_apply,dite_eq_left hx]
      have iff : mark u x hx = mark v y hy ↔ (u,x) = (v,y) := by
        constructor
        · exact fun h => Prod.ext (mark_inj h).1 (mark_inj h).2
        · rintro h
          cases h
          rfl
      simp only [iff]
    · have hne : (u,x) ≠ (v,y) := by rintro h; cases h; contradiction
      simp [put,hx,hne]
  simp [hy]

lemma put_gram (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    (put W U n)ᵀ * put W U n =
      diagonal (fun i : U × Mono W n => if i.2.deg < n then (1:ℝ) else 0) := by
  ext ⟨u,x⟩ ⟨v,y⟩
  rw [gram_entry,diagonal_apply,Matrix.one_apply]
  by_cases h : (u,x) = (v,y)
  · cases h
    simp
  simp [h]

lemma put_small (W U : Type) [Fintype W] [Fintype U] (n : ℕ) : Small (put W U n) := by
  intro v
  rw [← quad_gram,put_gram,quad,dotProduct,dotProduct]
  apply sum_le_sum
  intro i _
  simp only [mulVec_diagonal,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  split
  · exact le_rfl
  exact mul_self_nonneg _

omit [Fintype V] in
lemma Short.gram {R : Matrix (U × Mono W n) V ℝ} (h : Short R) :
    (put W U n)ᵀ * put W U n * R = R := by
  ext ⟨u,x⟩ v
  rw [put_gram,diagonal_mul]
  by_cases hx : x.deg < n
  · simp [hx]
  simp [hx,h u x v hx]

end LogRank.TangentFock
