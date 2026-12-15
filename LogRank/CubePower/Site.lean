module
public import LogRank.CubePower.Signals

/-! Embedding an operator into a single slot of a tensor product. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

def copiesVec (J : Type) [Fintype J] (v : κ → ℝ) := productVec (fun _ : J => v)

variable [DecidableEq J]
lemma copies_unit (v : κ → ℝ) (hv : v ⬝ᵥ v = 1) :
    copiesVec J v ⬝ᵥ copiesVec J v = 1 := by
  rw [copiesVec,productVec_dot]
  simp [hv]

lemma embed_action (Q : Mat κ) (f : J → ℝ) (v : κ → ℝ) :
    embedMat Q *ᵥ pairVec f v = pairVec f (Q *ᵥ v) := by
  ext ⟨i,j⟩
  simp [embedMat,pairVec,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma embed_positive [DecidableEq κ] {Q : Mat κ} (h : Q.PosSemidef) :
    (embedMat (ι := J) Q).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial,← embed_transpose,← embed_mul,root_gram] using
    posSemidef_conjTranspose_mul_self (embedMat (ι := J) (root h))

lemma embed_effect [DecidableEq κ] {Q : Mat κ} (h : Contractive Q) :
    Contractive (embedMat (ι := J) Q) := by
  have he : (1 : Mat (J × κ)) - embedMat Q = embedMat (1-Q) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases hi : i = k <;> simp [embedMat,Matrix.one_apply,hi]
  exact ⟨embed_positive h.1,he.symm ▸ embed_positive h.2⟩

def separate (i : J) : ι × (J → κ) ≃ ({j : J // j ≠ i} → κ) × (ι × κ) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt i (fun _ => κ))).trans
    (Equiv.prodAssoc _ _ _).symm).trans (Equiv.prodComm _ _)

def site [DecidableEq κ] (i : J) (Q : Mat (ι × κ)) : Mat (ι × (J → κ)) :=
  (embedMat Q).submatrix (separate i) (separate i)

lemma site_effect [DecidableEq ι] [DecidableEq κ] (i : J)
    {Q : Mat (ι × κ)} (h : Contractive Q) : Contractive (site i Q) :=
  (embed_effect h).reindex (separate i)

def insertAt (i : J) (v : κ → ℝ) (z : ι × κ → ℝ) : ι × (J → κ) → ℝ :=
  pairVec (copiesVec _ v) z ∘ separate i

omit [Fintype ι] [Fintype κ] in
lemma insertAt_sub (i : J) (v : κ → ℝ) (z w : ι × κ → ℝ) :
    insertAt i v (z-w) = insertAt i v z - insertAt i v w := by
  ext
  simp only [insertAt,Function.comp_apply,pairVec,Pi.sub_apply,mul_sub]

omit [Fintype ι] [Fintype κ] in
lemma insertAt_simple (i : J) (v : κ → ℝ) (f : ι → ℝ) :
    insertAt i v (pairVec f v) = pairVec f (copiesVec J v) := by
  funext z
  change (∏ j : {j // j ≠ i}, v (z.2 j)) * (f z.1 * v (z.2 i)) =
    f z.1 * ∏ j, v (z.2 j)
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => v (z.2 j)) i]
  ring

lemma site_action [DecidableEq κ] (i : J) (Q : Mat (ι × κ)) (f : ι → ℝ) (v : κ → ℝ) :
    site i Q *ᵥ pairVec f (copiesVec J v) = insertAt i v (Q *ᵥ pairVec f v) := by
  rw [← insertAt_simple i,site,Matrix.submatrix_mulVec_equiv,insertAt,
    Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,embed_action]
  rfl

omit [Fintype ι] [Fintype κ] in
lemma insertAt_eq (i : J) (v : κ → ℝ) (z : ι × κ → ℝ) (t : ι) (y : J → κ) :
    insertAt i v z (t,y) =
      productVec (β := fun _ : J => κ) (fun j => if j = i then fun b => z (t,b) else v) y := by
  rw [productVec,Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [ite_true,ne_eq]
  change (∏ j : {j // j ≠ i}, v (y j)) * z (t,y i) = z (t,y i) * _
  rw [mul_comm]
  apply congrArg
  exact prod_congr rfl fun j _ => by rw [ite_eq_right j.property]

lemma insertAt_orth (i j : J) (h : i ≠ j) (v : κ → ℝ) (z w : ι × κ → ℝ)
    (hz : ∀ t, (fun b => z (t,b)) ⬝ᵥ v = 0) :
    insertAt i v z ⬝ᵥ insertAt j v w = 0 := by
  rw [dotProduct,Fintype.sum_prod_type]
  refine sum_eq_zero fun t _ => ?_
  simp only [insertAt_eq]
  rw [← dotProduct,productVec_dot]
  apply prod_eq_zero (mem_univ i)
  rw [ite_eq_left rfl,ite_eq_right h]
  exact hz t

end LogRank.CubePower
