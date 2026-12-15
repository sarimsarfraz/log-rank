module
public import LogRank.TangentArity.Factorization
public import LogRank.ScaleAlgebra.Slots

/-! Viewing a distinguished slot and its companions as an ordinary word. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

abbrev pack (I A : Type) : I × (A → I) ≃ (Option A → I) :=
  (Equiv.piOptionEquivProd (β:=fun _ : Option A => I)).symm

abbrev splitAtSet (I : Type) (S : Finset (Option A)) :
    I × (A → I) ≃ Words I S × Words I Sᶜ :=
  (pack I A).trans (cutWords I S)

def allSlots (v a : I → ℝ) : Option A → I → ℝ := Option.rec v (fun _ => a)

def tensor (A : Type) [Fintype A] (a : I → ℝ) := product (fun _ : A => a)

omit [Fintype I] in
lemma productSplit (z : A → I → ℝ) (S : Finset A) (f : A → I) :
    product z f = product (fun i : S => z i.val) (fun i => f i.val) *
      product (fun i : ↥Sᶜ => z i.val) (fun i => f i.val) := by
  simp only [product]
  rw [prod_coe_sort S (fun i => z i (f i)),prod_coe_sort Sᶜ (fun i => z i (f i)),prod_mul_prod_compl]

lemma split_prod (v a : I → ℝ) (S : Finset (Option A)) :
    push (splitAtSet I S) *ᵥ prodVec v (tensor A a) =
      prodVec (product (fun i : S => allSlots v a i.val))
        (product (fun i : ↥Sᶜ => allSlots v a i.val)) := by
  ext i
  obtain ⟨⟨k,f⟩,rfl⟩ := (splitAtSet I S).surjective i
  rw [push_apply,Equiv.symm_apply_apply]
  change v k * (∏ j, a (f j)) = _
  refine Eq.trans (b:=product (allSlots v a) (pack I A (k,f))) ?_ ?_
  · rw [product,Fintype.prod_option]
    rfl
  exact productSplit _ S _

lemma split_square (S : Finset (Option A)) (v a : I → ℝ)
    (hv : vnorm v = 1) (ha : vnorm a = 1) (H : Mat (Words I S)) :
    vnorm (((H ⊗ₖ (1:Mat (Words I Sᶜ))) * push (splitAtSet I S)) *ᵥ
      prodVec v (tensor A a)) =
      vnorm (H *ᵥ product (fun i : S => allSlots v a i.val)) := by
  rw [← mulVec_mulVec,split_prod,kron_prodVec,one_mulVec,vnorm_prod,product_norm]
  have he : ∏ i : ↥Sᶜ, vnorm (allSlots v a i.val) = 1 := by
    exact prod_eq_one fun i _ => by cases i.val <;> simp [allSlots,hv,ha]
  rw [he,mul_one]

lemma split_card (S : Finset (Option A)) :
    Fintype.card I * Fintype.card (A → I) =
      Fintype.card (Words I S) * Fintype.card (Words I Sᶜ) := by
  simpa only [Fintype.card_prod] using Fintype.card_congr (splitAtSet I S)

omit [Fintype A] in
lemma word_card (S : Finset A) :
    Fintype.card (Words I S) = Fintype.card I ^ S.card := by
  unfold Words
  rw [Fintype.card_fun,Fintype.card_coe]

end LogRank.TangentArity.Cut
