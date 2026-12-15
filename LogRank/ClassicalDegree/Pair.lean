module
public import LogRank.ClassicalDegree.Fixed

/-!
# Embedding a fixed-field special linear group into a single pair

The change of basis rescales just the second coordinate. In the new
basis the two-variable Hermitian form on the pair is a skew scalar
times the determinant pairing.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]

open Matrix

variable {d : F} (hd : d ≠ 0)

def rescale (hd : d ≠ 0) : SL(2,F) →* SL(2,F) where
  toFun A := ⟨!![A 0 0,A 0 1 / d;d*A 1 0,A 1 1], by
    rw [det_fin_two_of,← mul_assoc,div_mul_cancel₀ _ hd]
    exact (det_fin_two _).symm.trans A.property⟩
  map_one' := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    apply SpecialLinearGroup.ext
    intro i j
    change !![(A*B) 0 0,(A*B) 0 1/d;d*(A*B) 1 0,(A*B) 1 1] i j =
      (!![A 0 0,A 0 1/d;d*A 1 0,A 1 1] * !![B 0 0,B 0 1/d;d*B 1 0,B 1 1]) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
      field_simp

lemma rescale_val (A : SL(2,F)) :
    (rescale hd A : Matrix (Fin 2) (Fin 2) F) = !![A 0 0,A 0 1/d;d*A 1 0,A 1 1] := rfl

lemma rescale_inj : Function.Injective (rescale hd) := by
  have h (A : SL(2,F)) : rescale (inv_ne_zero hd) (rescale hd A) = A := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rescale_val] <;> field_simp
  exact Function.LeftInverse.injective h

abbrev Pts := Fin 1 ⊕ Fin 1

def asPair (hd : d ≠ 0) (σ : F →+* F) :
    SL(2,↥(fixed σ)) →* SpecialLinearGroup Pts F :=
  (SpecialLinearGroup.reindex F (finSumFinEquiv (m := 1) (n := 1)).symm).toMonoidHom.comp
    ((rescale hd).comp (SpecialLinearGroup.map (fixed σ).subtype))

lemma asPair_inj (σ : F →+* F) : Function.Injective (asPair hd σ) := by
  have h : Function.Injective (SpecialLinearGroup.map (n := Fin 2) (fixed σ).subtype) := by
    intro A B e
    exact SpecialLinearGroup.ext _ _ fun i j => Subtype.ext
      (congrArg (fun X : SL(2,F) => X i j) e)
  exact (SpecialLinearGroup.reindex F (finSumFinEquiv (m := 1) (n := 1)).symm).injective.comp
    ((rescale_inj hd).comp h)

def line (hd : d ≠ 0) (σ : F →+* F) :
    SL(2,↥(fixed σ)) →* SpecialLinearGroup (Index (Fin 1) t) F where
  toFun A := block (asPair hd σ A) 1
  map_one' := by rw [map_one,block_one]
  map_mul' A B := by
    rw [map_mul]
    exact (congrArg (block _) (one_mul _)).symm.trans (block_mul _ _ _ _)

lemma line_inj (σ : F →+* F) : Function.Injective (line (t := t) hd σ) :=
  fun _ _ e => asPair_inj hd σ (block_first e)

variable {σ : F →+* F} (A : SL(2,↥(fixed σ))) (x : Index (Fin 1) t → F)

lemma line_tail : tail (line (t := t) hd σ A • x) = tail x := by
  change tail (block (asPair hd σ A) (1 : SpecialLinearGroup t F) • x) = _
  rw [block_smul,one_smul]
  rfl

lemma line_left : left (line (t := t) hd σ A • x) 0 =
    (A 0 0).val * left x 0 + (A 0 1).val * (right x 0 / d) := by
  change left (block (asPair hd σ A) (1 : SpecialLinearGroup t F) • x) 0 = _
  rw [block_smul]
  change (asPair hd σ A : Matrix Pts Pts F).mulVec (x ∘ Sum.inl) (.inl 0) = _
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique]
  change (A 0 0).val * left x 0 + ((A 0 1).val / d) * right x 0 = _
  field_simp

lemma line_right : right (line (t := t) hd σ A • x) 0 / d =
    (A 1 0).val * left x 0 + (A 1 1).val * (right x 0 / d) := by
  change right (block (asPair hd σ A) (1 : SpecialLinearGroup t F) • x) 0 / d = _
  rw [block_smul]
  change (asPair hd σ A : Matrix Pts Pts F).mulVec (x ∘ Sum.inl) (.inr 0) / d = _
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique]
  change (d * (A 1 0).val * left x 0 + (A 1 1).val * right x 0) / d = _
  field_simp

end LogRank.ClassicalDegree
