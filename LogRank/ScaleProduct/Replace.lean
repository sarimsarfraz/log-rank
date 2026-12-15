module

public import LogRank.ScaleProduct.Tensor

/-!
# Telescoping the product all the way to the product of means
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X J H U : Type} [Fintype X] [Fintype J] [Fintype H] [Fintype U]
  {W : J → Type} [∀ j, Fintype (W j)]
  {μ : Law X} {K q : ℝ} {w : X → ∀ j, W j → ℂ} {s : X → H → ℂ}

lemma telescope (μ : Law X) (f g h : X → U → ℂ) (t : U → ℝ) :
    μ.E (fun x => ‖(f x - h x) ⬝ᵥ lift t‖) ≤
      μ.E (fun x => ‖(f x - g x) ⬝ᵥ lift t‖) + μ.E (fun x => ‖(g x - h x) ⬝ᵥ lift t‖) := by
  rw [← Law.E_add]
  refine μ.E_mono fun x _ => ?_
  rw [← sub_add_sub_cancel (f x) (g x) (h x),add_dotProduct]
  exact norm_add_le _ _

section
variable [DecidableEq J]

lemma word_cost (hw : ∀ j, Controlled μ K (fun x => w x j)) (hs : Controlled μ K s)
    (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    {t : (∀ i, W i) × H → ℝ} (ht : vnorm t ≤ 1) (P : Finset J) :
    μ.E (fun x => ‖(word μ w s ∅ x - word μ w s P x) ⬝ᵥ lift t‖) ≤
      P.card * error K := by
  induction P using Finset.induction_on with
  | empty => simp [Law.E_const]
  | @insert j P hj ih =>
    refine (telescope μ _ (word μ w s P) _ t).trans ?_
    refine (add_le_add ih (word_step hw hs hk hr hq hj ht)).trans_eq ?_
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

lemma product_cost (hw : ∀ j, Controlled μ K (fun x => w x j)) (hs : Controlled μ K s)
    (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    {t : (∀ i, W i) × H → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖(productPair (product (w x)) (s x) -
      productPair (product (fun i => cmean μ (fun y => w y i))) (cmean μ s)) ⬝ᵥ
        lift t‖) ≤ ((Fintype.card J:ℝ)+1) * error K := by
  let m := product (fun i => cmean μ (fun y => w y i))
  have hm : cnorm m ≤ 1 := product_bound fun j => (hw j).mean
  have hh := word_cost hw hs hk hr hq ht univ
  have h0 (x : X) : frozen μ w ∅ x = w x := by funext j; simp [frozen]
  have h1 (x : X) : frozen μ w univ x = fun i => cmean μ (fun y => w y i) := by
    funext j
    simp [frozen]
  simp only [word,h0,h1,card_univ] at hh
  have hu : μ.E (fun x => ‖(productPair m (s x) - productPair m (cmean μ s)) ⬝ᵥ
      lift t‖) ≤ error K := by
    apply hs.replace hk hr hq (g := fun _ => m) (fun _ _ => hm)
      (Equiv.prodComm _ _) _ ht
    intro x
    funext z
    simp only [Function.comp_apply,Pi.sub_apply,productPair,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [add_mul,one_mul]
  exact (telescope μ _ (fun x => productPair m (s x)) _ t).trans (add_le_add hh hu)

end

/-- It suffices to regularize the individual factors. At each replacement
the other factors have norm at most one and may still depend on the sample. -/
theorem complement_cost (hw : ∀ j, Controlled μ K (fun x => w x j)) (hs : Controlled μ K s)
    (hk : 2 ≤ K) (hr : Room K (Fintype.card J)) (j : J)
    {t : Rest W j × H → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖(complement j (w x) (s x) -
      complement j (fun i => cmean μ (fun y => w y i)) (cmean μ s)) ⬝ᵥ
        (fun l => (t l : ℂ))‖) ≤ K^(-(base/1024)) := by
  have hq : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  have h := product_cost (J := {i : J // i ≠ j}) (W := fun i => W i.val)
    (w := fun x i => w x i.val) (fun i => hw i.val) hs hk hr hq ht
  refine h.trans (le_trans ?_ (hr.total hk hq))
  exact mul_le_mul_of_nonneg_right (add_le_add_left
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)) _) (error_pos hk).le

end LogRank.ScaleProduct
