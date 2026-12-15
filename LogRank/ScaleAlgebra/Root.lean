module

public import LogRank.ScaleAlgebra.Transport

/-!
# Order and continuity of positive square roots
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped Matrix.Norms.Frobenius

variable {I J : Type} [Fintype I] [DecidableEq I] {A B : Mat I}

lemma equal_of_dom (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : Dom A B) (k : Dom B A) : A = B := by
  have ht := ha.isHermitian.sub hb.isHermitian
  have he : ht.eigenvalues = fun _ => 0 := by
    funext i
    rw [← (frame ht).op_basis ht.eigenvalues i,spectral,quad_sub]
    exact sub_eq_zero.mpr (le_antisymm (h _) (k _))
  apply sub_eq_zero.mp
  rw [← spectral ht,he,Frame.op_zero]

private lemma quad_difference (ht : (A-B).IsHermitian) (i : I) :
    let v := (frame ht).U.col i
    quad (A * A - B * B) v =
      ht.eigenvalues i * quad A v + quad B v * ht.eigenvalues i := by
  let e := frame ht
  let f := ht.eigenvalues
  have he : e.op f = A - B := spectral ht
  have hh : A * A - B * B = e.op f * A + B * e.op f := by
    rw [he,Matrix.sub_mul,Matrix.mul_sub]
    abel
  dsimp only
  change quad _ (e.U.col i) = f i * quad _ (e.U.col i) + quad _ (e.U.col i) * f i
  rw [hh,quad_plus,← gram_entry,← gram_entry,← gram_entry,← gram_entry,
    ← Matrix.mul_assoc e.Uᵀ (e.op f),e.act_op,Matrix.mul_assoc (diagonal f),
    Matrix.mul_assoc (diagonal f),Matrix.diagonal_mul,
    ← Matrix.mul_assoc e.Uᵀ B,Matrix.mul_assoc (e.Uᵀ * B),e.op_act,
    ← Matrix.mul_assoc _ _ (diagonal f),Matrix.mul_diagonal]

/-- On an eigenvector of the difference, the quadratic form of the
difference of squares is the eigenvalue times a nonnegative sum. -/
lemma square_dom (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : Dom (A*A) (B*B)) : Dom A B := by
  have ht := ha.isHermitian.sub hb.isHermitian
  have he : ∀ i, ht.eigenvalues i ≤ 0 := by
    intro i
    let v := (frame ht).U.col i
    have he : ht.eigenvalues i = quad A v - quad B v := by
      rw [← (frame ht).op_basis ht.eigenvalues i,spectral,quad_sub]
    have hu := quad_difference ht i
    dsimp only at hu
    rw [quad_sub] at hu
    by_contra! hh
    have h0 : 0 ≤ quad B v := quad_nonneg hb _
    have h1 : 0 < quad A v := by linarith
    exact (not_lt_of_ge (h v)) (sub_pos.mp (hu.trans_gt
      (add_pos_of_pos_of_nonneg (mul_pos hh h1) (mul_nonneg h0 hh.le))))
  have hu := (frame ht).op_dom (g := fun _ => 0) he
  rw [spectral,Frame.op_zero] at hu
  intro v
  have hv := hu v
  rw [quad_sub] at hv
  simpa only [quad,Matrix.zero_mulVec,dotProduct_zero,sub_nonpos] using hv

lemma square_unique (ha : A.PosSemidef) (hb : B.PosSemidef) (h : A * A = B * B) :
    A = B := by
  exact equal_of_dom ha hb (square_dom ha hb (by rw [h]; exact Dom.refl _))
    (square_dom hb ha (by rw [h]; exact Dom.refl _))

lemma pull_root [Fintype J] [DecidableEq J] (e : J ≃ I) (ha : A.PosSemidef) :
    pull e (root ha) = root (pull_psd e ha) := by
  apply square_unique (pull_psd _ (root_psd _)) (root_psd _)
  rw [← pull_mul,root_mul,root_mul]

lemma root_ball (ha : A.PosSemidef) (h : A.trace ≤ 1) : root ha ∈ coneBall I := by
  refine ⟨root_psd _,?_⟩
  rw [fnorm_iff (by norm_num),hs2_tr,root_gram,one_pow]
  exact h

/-- The square map on the compact positive Frobenius ball is an embedding. -/
theorem continuous_root {T : Type} [TopologicalSpace T] {F : T → Mat I}
    (hf : Continuous F) (hp : ∀ t, (F t).PosSemidef) (hb : ∀ t, (F t).trace ≤ 1) :
    Continuous (fun t => root (hp t)) := by
  let : CompactSpace (coneBall I) := isCompact_iff_compactSpace.mp coneBall_compact
  let g : coneBall I → Mat I := fun X => X.val * X.val
  let f : T → coneBall I := fun t => ⟨_,root_ball (hp t) (hb t)⟩
  have hg : Continuous g := continuous_subtype_val.matrix_mul continuous_subtype_val
  have hi : Function.Injective g := fun x y h =>
    Subtype.ext (square_unique x.property.1 y.property.1 h)
  have hgt : g ∘ f = F := funext fun t => root_mul (hp t)
  have ht : Continuous f := (hg.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (by rw [hgt]; exact hf)
  exact continuous_subtype_val.comp ht

end LogRank.ScaleAlgebra
