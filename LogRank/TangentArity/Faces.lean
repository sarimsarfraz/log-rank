module
public import LogRank.TangentArity.Check
public import LogRank.TangentFactor.Split

/-! Single-factor tests commute with products of output contractions. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
  {W : J → Type} [∀ j, Fintype (W j)] {G : Matrix (∀ j, W j) I ℝ} {R : ℝ}

lemma axis_op (h : Op G R) (i : J) : Op (face G i) R :=
  (Op.push (Equiv.piSplitAt i W).injective).on_left h

lemma tensor_unit {A : ∀ i, Mat (W i)} (h : ∀ i, Op (A i) 1) :
    Op (tensorMap A) 1 := by
  simpa only [prod_const_one] using (Op.product (a:=fun _ => 1) h)

def otherMap (A : ∀ i, Mat (W i)) (i : J) : Mat (Other W i) :=
  tensorMap (fun j : Rest i => A j.val)

lemma other_unit {A : ∀ i, Mat (W i)} (h : ∀ i, Op (A i) 1) (i : J) :
    Op (otherMap A i) 1 := tensor_unit (fun j : Rest i => h j.val)

lemma face_commute (A : ∀ i, Mat (W i)) (i : J) :
    push (Equiv.piSplitAt i W) * tensorMap A =
      (A i ⊗ₖ otherMap A i) * push (Equiv.piSplitAt i W) := by
  ext x y
  obtain ⟨x,rfl⟩ := (Equiv.piSplitAt i W).surjective x
  rw [push_mul_apply,Equiv.symm_apply_apply,mul_push_apply,kron_entry]
  exact (ScaleModel.split_prod i (fun j => A j (x j) (y j))).symm.trans (mul_comm _ _)

omit [Fintype I] in
lemma face_tensor (G : Matrix (∀ j, W j) I ℝ) (A : ∀ i, Mat (W i)) (i : J) :
    face (tensorMap A * G) i = (A i ⊗ₖ otherMap A i) * face G i := by
  rw [face,← Matrix.mul_assoc,face_commute,Matrix.mul_assoc,face]

lemma test_tensor (G : Matrix (∀ j, W j) I ℝ) (A : ∀ i, Mat (W i)) (i : J)
    (x : I → ℝ) (z : W i → ℝ) :
    test (face (tensorMap A * G) i) x z =
      otherMap A i *ᵥ test (face G i) x ((A i)ᵀ *ᵥ z) := by
  rw [face_tensor,test,test,block,← mulVec_mulVec,asMat_mul,transpose_mul,
    transpose_mul,transpose_transpose,← mulVec_mulVec,← mulVec_mulVec]
  rfl

lemma test_tensor_le (G : Matrix (∀ j, W j) I ℝ) {A : ∀ i, Mat (W i)}
    (h : ∀ i, Op (A i) 1) (i : J)
    (x : I → ℝ) (z : W i → ℝ) :
    vnorm (test (face (tensorMap A * G) i) x z) ≤
      vnorm (test (face G i) x ((A i)ᵀ *ᵥ z)) := by
  rw [test_tensor]
  simpa only [one_mul] using (other_unit h i).apply (test (face G i) x ((A i)ᵀ *ᵥ z))



variable {X : Type} [Fintype X] {μ : Law X} {u : Signal μ I}
  {q δ : ℝ} {A : ∀ i, Mat (W i)}

lemma face_estimate (i : J) (z : W i → ℝ) :
    quad (front u (face G i)) z =
      μ.E (fun x => vnorm (contract i z (G *ᵥ u.v x))^2) := by
  rw [front_quad]
  exact μ.E_congr fun x _ => by rw [← face_test]; rfl

lemma compress_axis (h : ∀ i, Op (A i) 1) (i : J)
    (hh : High (front u (face G i)) q) (he : A i = 1-hh.Q) (z : W i → ℝ) :
    μ.E (fun x => vnorm (contract i z ((tensorMap A * G) *ᵥ u.v x))^2) ≤
      q * vnorm z^2 := by
  have hu := hh.upper z
  rw [quad_smul,quad_one,← vnorm_sq,← he] at hu
  have hs : (A i)ᵀ = A i := by rw [he,transpose_sub,transpose_one,hh.symm]
  have hq := quad_compress (A i) (front u (face G i)) z
  rw [hs] at hq
  rw [hq,front_quad] at hu
  refine le_trans ?_ hu
  refine μ.E_mono fun x _ => ?_
  rw [← face_test]
  have ht := test_tensor_le G h i (u.v x) z
  rw [hs] at ht
  exact pow_le_pow_left₀ (vnorm_nn _) ht 2

lemma compressed (h : ∀ i, Op (A i) 1)
    (hn : ∀ i, ∃ H : High (front u (face G i)) q, A i = 1-H.Q)
    (hr : 1 ≤ R) (i : J) (z : W i → ℝ) :
    μ.E (fun x => vnorm (contract i z ((R⁻¹ • (tensorMap A * G)) *ᵥ u.v x))^2) ≤
      q * vnorm z^2 := by
  obtain ⟨H,he⟩ := hn i
  refine le_trans ?_ (compress_axis h i H he z)
  refine μ.E_mono fun x _ => ?_
  have hh : contract i z ((R⁻¹ • (tensorMap A * G)) *ᵥ u.v x) =
      R⁻¹ • contract i z ((tensorMap A * G) *ᵥ u.v x) := by
    ext a
    simp only [contract,smul_mulVec,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]
  have hr' : 0 < R := by linarith
  rw [hh,vnorm_scale,abs_of_pos (inv_pos.mpr hr')]
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hr').le (vnorm_nn _))
    (mul_le_of_le_one_left (vnorm_nn _) (inv_le_one_of_one_le₀ hr)) 2

end LogRank.TangentArity.Cut
