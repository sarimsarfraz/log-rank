module

public import LogRank.ScaleProduct.Pair

/-!
# Isolating one high slot in a product with a low factor
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X J H : Type} [Fintype X] [Fintype J] [Fintype H]
  {W : J → Type} [∀ j, Fintype (W j)]
  {μ : Law X} {K q : ℝ} {w : X → ∀ j, W j → ℂ} {s : X → H → ℂ}

lemma product_sq [DecidableEq J] (u : ∀ j, W j → ℂ) : cnorm (product u)^2 = ∏ j, cnorm (u j)^2 := by
  simp only [cnorm_sq,product,norm_prod,← Finset.prod_pow]
  exact (Fintype.prod_sum (fun j x => ‖u j x‖^2)).symm

lemma product_bound [DecidableEq J] {u : ∀ j, W j → ℂ} (hu : ∀ j, cnorm (u j) ≤ 1) :
    cnorm (product u) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [product_sq,one_pow]
  exact (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => sq_nonneg _)
    (fun j _ => pow_le_one₀ (cnorm_nn _) (hu j))).trans_eq prod_const_one

lemma pair_bound {U : Type} [Fintype U] {u : U → ℂ} {v : H → ℂ}
    (hu : cnorm u ≤ 1) (hv : cnorm v ≤ 1) : cnorm (productPair u v) ≤ 1 :=
  (cnorm_pair u v).trans_le ((mul_le_of_le_one_right (cnorm_nn _) hv).trans hu)

variable [DecidableEq J]

def remainder (j : J) (u : ∀ j, W j → ℂ) (v : H → ℂ) : Rest W j × H → ℂ :=
  productPair (product (fun i : {i : J // i ≠ j} => u i.val)) v

lemma remainder_bound (j : J) {u : ∀ j, W j → ℂ} {v : H → ℂ}
    (hu : ∀ j, cnorm (u j) ≤ 1) (hv : cnorm v ≤ 1) : cnorm (remainder j u v) ≤ 1 :=
  pair_bound (U := Rest W j) (u := product (fun i : {i : J // i ≠ j} => u i.val))
    (product_bound (J := {i : J // i ≠ j}) (W := fun i => W i.val)
      (u := fun i => u i.val) (fun i => hu i.val)) hv

omit [∀ j, Fintype (W j)] [Fintype H] in
lemma isolate (j : J) (u : ∀ j, W j → ℂ) (v : H → ℂ) (z : ∀ j, W j) (h : H) :
    productPair (product u) v (z,h) =
      u j (z j) * remainder j u v ((fun i => z i.val),h) := by
  simp only [productPair,remainder,product]
  rw [Fintype.prod_eq_mul_prod_compl j,Finset.prod_subtype _ (p := fun i => i ≠ j)
    (by intro i; simp),mul_assoc]

/-- Reorder the slots so the distinguished one occurs first. -/
def firstSlot (W : J → Type) (H : Type) (j : J) :
    ((∀ i, W i) × H) ≃ W j × (Rest W j × H) :=
  ((Equiv.piSplitAt j W).prodCongr (Equiv.refl H)).trans (Equiv.prodAssoc _ _ _)

def frozen (μ : Law X) (w : X → ∀ j, W j → ℂ) (P : Finset J) (x : X) (j : J) : W j → ℂ :=
  if j ∈ P then cmean μ (fun y => w y j) else w x j

def word (μ : Law X) (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ) (P : Finset J) (x : X) :=
  productPair (product (frozen μ w P x)) (s x)

omit [∀ j, Fintype (W j)] [Fintype H] in
lemma word_difference (μ : Law X) (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ)
    {P : Finset J} {j : J} (hj : j ∉ P) (x : X) :
    (word μ w s P x - word μ w s (insert j P) x) ∘ (firstSlot W H j).symm =
      productPair (w x j - cmean μ (fun y => w y j))
        (remainder j (frozen μ w P x) (s x)) := by
  funext u
  obtain ⟨⟨z,h⟩,rfl⟩ := (firstSlot W H j).surjective u
  have he : remainder j (frozen μ w (insert j P) x) (s x) =
      remainder j (frozen μ w P x) (s x) := by
    have hh : (fun i : {i : J // i ≠ j} => frozen μ w (insert j P) x i.val) =
        (fun i : {i : J // i ≠ j} => frozen μ w P x i.val) := by
      funext i
      simp only [frozen,mem_insert,i.property,false_or]
    rw [remainder,remainder,hh]
  rw [Function.comp_apply,Equiv.symm_apply_apply,Pi.sub_apply,word,word,
    isolate j,isolate j,he]
  change _ = (w x j (z j) - cmean μ (fun y => w y j) (z j)) *
    remainder j (frozen μ w P x) (s x) ((fun i => z i.val),h)
  rw [← sub_mul]
  simp only [frozen,hj,ite_false,mem_insert_self,ite_true]

omit [Fintype J] in
lemma frozen_bound (hw : ∀ j, Controlled μ K (fun x => w x j)) (P : Finset J)
    (x : X) (hx : 0 < μ x) (j : J) : cnorm (frozen μ w P x j) ≤ 1 := by
  unfold frozen
  split
  · exact (hw j).mean
  exact (hw j).bound x hx

theorem word_step (hw : ∀ j, Controlled μ K (fun x => w x j)) (hs : Controlled μ K s)
    (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    {P : Finset J} {j : J} (hj : j ∉ P) {t : (∀ i, W i) × H → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖(word μ w s P x - word μ w s (insert j P) x) ⬝ᵥ lift t‖) ≤ error K :=
  (hw j).replace (V := Rest W j × H) (Z := (∀ i, W i) × H) hk hr hq
    (fun x hx => remainder_bound j (frozen_bound hw P x hx) (hs.bound x hx))
    (firstSlot W H j).symm (word_difference μ w s hj) ht

end LogRank.ScaleProduct
