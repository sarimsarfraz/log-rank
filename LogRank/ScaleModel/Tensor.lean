module
public import LogRank.ScaleModel.Spectrum

/-! Heterogeneous products of vectors and linear maps, including the empty family. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {U V W : I → Type}
  [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

def tensorMap (A : ∀ i, Matrix (V i) (U i) ℝ) : Matrix (∀ i, V i) (∀ i, U i) ℝ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

lemma product_dot (v w : ∀ i, U i → ℝ) :
    product v ⬝ᵥ product w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, product]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

lemma product_norm (v : ∀ i, U i → ℝ) :
    vnorm (product v) = ∏ i, vnorm (v i) := by
  rw [vnorm, product_dot, Real.sqrt_prod _ (fun _ _ => dot_nn _)]
  rfl

lemma product_le {a : I → ℝ} {v : ∀ i, U i → ℝ} (h : ∀ i, vnorm (v i) ≤ a i) :
    vnorm (product v) ≤ ∏ i, a i := by
  rw [product_norm]
  exact prod_le_prod₀ (fun _ _ => vnorm_nn _) (fun i _ => h i)

lemma product_unit {v : ∀ i, U i → ℝ} (h : ∀ i, vnorm (v i) ≤ 1) :
    vnorm (product v) ≤ 1 := by
  simpa only [prod_const_one] using product_le (a := fun _ => 1) h

omit [∀ i, Fintype (V i)] in
lemma tensorMap_apply (A : ∀ i, Matrix (V i) (U i) ℝ) (v : ∀ i, U i → ℝ) :
    tensorMap A *ᵥ product v = product (fun i => A i *ᵥ v i) := by
  funext x
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, tensorMap, of_apply, product]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

omit [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] in
lemma tensorMap_mul (A : ∀ i, Matrix (V i) (U i) ℝ) (B : ∀ i, Matrix (U i) (W i) ℝ) :
    tensorMap A * tensorMap B = tensorMap (fun i => A i * B i) := by
  ext x y
  simp only [tensorMap, Matrix.mul_apply, of_apply]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

omit [∀ i, Fintype (V i)] [∀ i, Fintype (U i)] [DecidableEq I] in
lemma tensorMap_transpose (A : ∀ i, Matrix (V i) (U i) ℝ) :
    (tensorMap A)ᵀ = tensorMap (fun i => (A i)ᵀ) := rfl

omit [∀ i, Fintype (V i)] [∀ i, Fintype (U i)] [DecidableEq I] in
lemma tensorMap_smul (a : I → ℝ) (A : ∀ i, Matrix (V i) (U i) ℝ) :
    tensorMap (fun i => a i • A i) = (∏ i, a i) • tensorMap A := by
  ext x y
  simp only [tensorMap, of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

omit [∀ i, Fintype (U i)] [DecidableEq I] in
lemma tensorMap_one (U : I → Type) [∀ i, DecidableEq (U i)] :
    tensorMap (fun i => (1 : Mat (U i))) = 1 := by
  ext x y
  simp only [tensorMap, of_apply, Matrix.one_apply, prod_boole, mem_univ, forall_true_left,
    funext_iff]

lemma tensorMap_psd {A : ∀ i, Mat (U i)} (h : ∀ i, (A i).PosSemidef) :
    (tensorMap A).PosSemidef := by
  have ht := gram_psd (tensorMap fun i => root (h i))
  simpa only [tensorMap_transpose, tensorMap_mul, root_gram] using ht


omit [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] in
lemma tensorMap_add (A B : ∀ i, Matrix (V i) (U i) ℝ) :
    tensorMap (fun i => A i + B i) =
      ∑ s ∈ (univ : Finset I).powerset, tensorMap (fun i => if i ∈ s then A i else B i) := by
  ext x y
  simp only [tensorMap, of_apply, Matrix.sum_apply, Matrix.add_apply]
  rw [Finset.prod_add (fun i => A i (x i) (y i)) (fun i => B i (x i) (y i))]
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_sdiff (subset_univ s), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]

lemma tensorMap_mono {A B : ∀ i, Mat (U i)}
    (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (h : ∀ i, Dom (A i) (B i)) :
    Dom (tensorMap A) (tensorMap B) := by
  let C := fun i => B i - A i
  have hc (i : I) : (C i).PosSemidef :=
    (h i).psd (symm_of_psd (ha i)) (symm_of_psd (hb i))
  have he : B = fun i => C i + A i := funext (fun i => (sub_add_cancel _ _).symm)
  rw [he, tensorMap_add]
  intro v
  rw [quad_sum]
  have hzero : ∅ ∈ (univ : Finset I).powerset := mem_powerset.mpr (empty_subset _)
  refine le_trans ?_ (single_le_sum (f := fun s =>
    quad (tensorMap fun i => if i ∈ s then C i else A i) v) ?_ hzero)
  · simp
  · intro s _
    refine quad_nonneg (tensorMap_psd ?_) v
    intro i
    split
    · exact hc i
    · exact ha i

lemma Op.gram_dom {T : Type} [Fintype T] {A : Matrix T I ℝ} {a : ℝ} (h : Op A a) :
    Dom (Aᵀ*A) (a^2 • (1 : Mat I)) := by
  intro v
  rw [quad_gram, quad_smul, quad_one]
  exact h.quad v

lemma Op.product {A : ∀ i, Matrix (V i) (U i) ℝ} {a : I → ℝ}
    (h : ∀ i, Op (A i) (a i)) : Op (tensorMap A) (∏ i, a i) := by
  have ha : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => (h i).nn
  have hm : Dom ((tensorMap A)ᵀ * tensorMap A)
      ((∏ i, a i)^2 • (1 : Mat (∀ i, U i))) := by
    rw [tensorMap_transpose, tensorMap_mul, ← tensorMap_one U, ← prod_pow,
      ← tensorMap_smul]
    refine tensorMap_mono (fun i => gram_psd _) (fun i =>
      PosSemidef.one.smul (sq_nonneg _)) (fun i v => ?_)
    rw [quad_gram, quad_smul, quad_one]
    exact (h i).quad v
  refine ⟨ha, fun v => ?_⟩
  have ht := hm v
  rw [quad_gram, quad_smul, quad_one] at ht
  rwa [vnorm_iff (mul_nonneg ha (vnorm_nn _)), mul_pow, vnorm_sq]


open ScaleCuts

variable {X : Type} [Fintype X] {μ : Law X} {u : X → ∀ i, U i → ℝ} {a : I → ℝ}

omit [∀ i, Fintype (U i)] [DecidableEq I] in
lemma independent_eq (μ : Law X) (u : X → ∀ i, U i → ℝ) :
    independent μ u = tensorMap (fun i => second μ (fun x => u x i)) := by
  ext x y
  simp only [independent, of_apply, second, tensorMap, Law.E, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, projector, vecMulVec_apply]

lemma independent_dom (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, Spread μ (fun x => u x i) (a i)) :
    Dom (independent μ u) ((∏ i, a i) • (1 : Mat (∀ i, U i))) := by
  rw [independent_eq, ← tensorMap_one U, ← tensorMap_smul]
  exact tensorMap_mono (fun i => second_psd _ _)
    (fun i => PosSemidef.one.smul (ha i)) (fun i => spread_iff.mp (h i))

lemma product_spread {C D K b ε : ℝ} {L : ℕ} (hm : Multi C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hlarge : (2+D+Fintype.card I+1/b+log (2/ε))^L ≤ log K)
    (hU : (Fintype.card (∀ i, U i) : ℝ) ≤ K^D)
    (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : ∀ i, Scalar μ K b (fun x => u x i))
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, Spread μ (fun x => u x i) (a i)) :
    ∃ Δ : Mat (∀ i, U i), Δ.PosSemidef ∧ Δ.trace ≤ 2*ε^2 ∧
      Dom (second μ (fun x => product (u x)))
        ((2*(multiplier C D b)^(2*Fintype.card I) * ∏ i, a i) • 1 + Δ) := by
  have hm' := hm (X := X) (I := I) (U := U) hK hD hb hb' he he' hlarge
  have eq : (fun i j : I => Classical.propDecidable (i=j)) = (inferInstance : DecidableEq I) :=
    Subsingleton.elim _ _
  rw [eq] at hm'
  obtain ⟨Δ, hd, ht, he⟩ := hm' hU μ u hu hs
  refine ⟨Δ, hd, ht, he.trans ?_⟩
  have hp : 0 ≤ 2*(multiplier C D b)^(2*Fintype.card I) := by unfold multiplier; positivity
  have hh := ((independent_dom (μ := μ) (u := u) (a := a) ha h).scale hp).plus (Dom.refl Δ)
  rwa [smul_smul] at hh


lemma image_dom {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    {f : X → V → ℝ} {A : Matrix W V ℝ} {Δ : Mat V} {a b : ℝ}
    (ha : 0 ≤ a) (hA : Op A b) (hd : Δ.PosSemidef)
    (h : Dom (second μ f) (a • 1 + Δ)) :
    μ.E (fun x => vnorm (A *ᵥ f x)^2) ≤ (a*Fintype.card W + Δ.trace)*b^2 := by
  have he := h.pair (gram_psd A)
  have hv := hA.gram_dom.pair hd
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at hv
  rw [trace_mul_comm, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add,
    trace_smul, smul_eq_mul, ← hs2_tr, trace_mul_comm Δ] at he
  simp only [vnorm_sq, ← quad_gram, trace_second]
  linarith only [he, hv, mul_le_mul_of_nonneg_left hA.hs_bound ha]

lemma product_image {Z : Type} [Fintype Z] {A : Matrix Z (∀ i, U i) ℝ}
    {C D K R b ε : ℝ} {L : ℕ} (hm : Multi C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hlarge : (2+D+Fintype.card I+1/b+log (2/ε))^L ≤ log K)
    (hU : (Fintype.card (∀ i, U i) : ℝ) ≤ K^D)
    (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : ∀ i, Scalar μ K b (fun x => u x i))
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, Spread μ (fun x => u x i) (a i)) (hA : Op A R) :
    μ.E (fun x => vnorm (A *ᵥ product (u x))^2) ≤
      (2*(multiplier C D b)^(2*Fintype.card I) * (∏ i, a i) * Fintype.card Z + 2*ε^2)*R^2 := by
  obtain ⟨Δ, hd, ht, hh⟩ := product_spread (μ := μ) (u := u) (a := a) hm hK hD hb hb' he he' hlarge hU hu hs ha h
  have hp : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => ha _
  have hz : 0 ≤ 2*(multiplier C D b)^(2*Fintype.card I) * (∏ i, a i) := by
    unfold multiplier
    positivity
  exact (image_dom (μ := μ) (f := fun x => product (u x)) hz hA hd hh).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right ht _) (sq_nonneg _))

end LogRank.ScaleModel
