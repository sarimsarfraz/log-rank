module
public import LogRank.ScaleWeight.Main
public import LogRank.ScaleProduct.Spec
public import LogRank.ScaleModel.ComplexTensor

/-! Permuting one high output slot to the front of a weighted tensor cut. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

def split (W : J → Type) (H : Type) (j : J) :
    ((∀ j, W j) × H) ≃ W j × (Rest W j × H) :=
  ((Equiv.piSplitAt j W).prodCongr (Equiv.refl H)).trans (Equiv.prodAssoc _ _ _)

def slot (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) := push (split W H j) * A

lemma slot_op (j : J) (h : Op A R) : Op (slot j A) R :=
  (Op.push (split W H j).injective).on_left h

lemma lift_slot (j : J) (C : Matrix (W j × (Rest W j × H)) (V × U) ℝ) (h : Op C R) :
    ∃ A : Matrix ((∀ j, W j) × H) (V × U) ℝ, Op A R ∧ slot j A = C := by
  let e := split W H j
  refine ⟨(push e)ᵀ * C,(Op.push e.injective).transpose.on_left h,?_⟩
  have hh : push e * (push e)ᵀ = 1 := by
    rw [ScaleAlgebra.push_perm]
    simpa only [ScaleAlgebra.push_perm,Equiv.symm_symm] using push_gram e.symm.injective
  rw [slot,← Matrix.mul_assoc,hh,Matrix.one_mul]

omit [∀ j, Fintype (W j)] in
lemma split_word {𝕜 : Type} [CommMonoid 𝕜] (j : J) (f g : ∀ j, W j → 𝕜) (x : ∀ j, W j) :
    mixedWord j f g x =
      f j (x j) * product (fun i : {i : J // i ≠ j} => g i.val) (fun i => x i.val) := by
  unfold mixedWord product
  rw [← mul_prod_erase _ _ (mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  rw [← prod_subtype (univ.erase j) (p := fun i => i ≠ j)
    (fun i => by simp) (fun i => g i (x i))]
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

omit [∀ j, Fintype (W j)] in
lemma self_word {𝕜 : Type} [CommMonoid 𝕜] (j : J) (f : ∀ j, W j → 𝕜) :
    mixedWord j f f = product f := by simp [mixedWord]

omit [∀ j, Fintype (W j)] [Fintype H] in
lemma split_apply {𝕜 : Type} [CommMonoid 𝕜] (j : J) (f g : ∀ j, W j → 𝕜)
    (t : H → 𝕜) (x : (∀ j, W j) × H) :
    productPair (mixedWord j f g) t x =
      productPair (f j) (productPair (product (fun i : {i : J // i ≠ j} => g i.val)) t)
        (split W H j x) := by
  rw [productPair,split_word,mul_assoc]
  rfl

lemma regroup {𝕜 : Type} [CommSemiring 𝕜] (cast : ℝ → 𝕜) (j : J)
    (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (f g : ∀ j, W j → 𝕜) (t : H → 𝕜) (x : V × U → ℝ) :
    productPair (mixedWord j f g) t ⬝ᵥ (fun i => cast ((A *ᵥ x) i)) =
      productPair (f j) (productPair (product (fun i : {i : J // i ≠ j} => g i.val)) t) ⬝ᵥ
        (fun i => cast ((slot j A *ᵥ x) i)) := by
  rw [dotProduct,dotProduct,← Equiv.sum_comp (split W H j)]
  refine sum_congr rfl fun i _ => ?_
  rw [split_apply,slot,← mulVec_mulVec,push_apply,Equiv.symm_apply_apply]

lemma regroup_real (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (f g : ∀ j, W j → ℝ) (t : H → ℝ) (x : V × U → ℝ) :
    prodVec (mixedWord j f g) t ⬝ᵥ (A *ᵥ x) =
      prodVec (f j) (prodVec (except j g) t) ⬝ᵥ (slot j A *ᵥ x) :=
  regroup id j A f g t x

lemma regroup_complex (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (f g : ∀ j, W j → ℂ) (t : H → ℂ) (x : V → ℝ) (y : U → ℝ) :
    productPair (mixedWord j f g) t ⬝ᵥ lift (A *ᵥ prodVec x y) =
      evalPair (slot j A) x y (f j) (complement j g t) :=
  regroup Complex.ofReal j A f g t _

end LogRank.ScaleAssemble
