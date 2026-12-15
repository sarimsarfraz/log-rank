module
public import LogRank.ScaleModel.OneGroup

/-! Reordering one tensor position into the last slot and permuting powers. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {I X U : Type} [Fintype I] [DecidableEq I] [Fintype U] {T : I → Type}
  [∀ i, Fintype (T i)]

abbrev Rest (i : I) := {j : I // j ≠ i}

omit [Fintype I] in
def toLast (T : I → Type) (i : I) :
    (∀ j, T j) ≃ (∀ j : Rest i, T j.val) × T i :=
  (Equiv.piSplitAt i T).trans (Equiv.prodComm _ _)

omit [Fintype I] [∀ i, Fintype (T i)] in
lemma toLast_apply (i : I) (x : ∀ j, T j) :
    toLast T i x = (fun j : Rest i => x j.val,x i) := rfl

omit [∀ i, Fintype (T i)] in
def restProd {𝕜 : Type} [CommMonoid 𝕜] (i : I) (v : ∀ j, T j → 𝕜) :=
  product (fun j : Rest i => v j.val)

lemma split_prod {𝕜 : Type} [CommMonoid 𝕜] (i : I) (f : I → 𝕜) :
    (∏ j : Rest i, f j.val) * f i = ∏ j, f j := by
  rw [mul_comm,← Finset.prod_subtype (univ.erase i) (by simp) f]
  exact Finset.mul_prod_erase _ _ (mem_univ i)

omit [∀ i, Fintype (T i)] in
lemma split_product {𝕜 : Type} [CommMonoid 𝕜] (i : I) (v : ∀ j, T j → 𝕜) (x : ∀ j, T j) :
    restProd i v (fun j => x j.val) * v i (x i) = product v x :=
  split_prod i (fun j => v j (x j))

lemma product_last (i : I) (v : ∀ j, T j → ℝ) :
    push (toLast T i).symm *ᵥ prodVec (restProd i v) (v i) = product v := by
  funext x
  rw [push_apply]
  exact split_product i v x

lemma cproduct_last (i : I) (v : ∀ j, T j → ℂ) :
    opC (push (toLast T i).symm) (pair (restProd i v) (v i)) = product v := by
  funext x
  rw [opC_push]
  exact split_product i v x

omit [∀ i, Fintype (T i)] in
lemma restProd_congr {𝕜 : Type} [CommMonoid 𝕜] (i : I) {v w : ∀ j, T j → 𝕜}
    (h : ∀ j, j ≠ i → v j = w j) :
    restProd i v = restProd i w := by
  unfold restProd
  congr 1
  exact funext fun j => h j.val j.property

def powerOrder (I U : Type) [Fintype I] : Word U (Fintype.card I) ≃ (I → U) :=
  (Fintype.equivFin I).symm.arrowCongr (Equiv.refl U)

omit [DecidableEq I] in
lemma power_order_apply (v : U → ℝ) :
    push (powerOrder I U) *ᵥ power (Fintype.card I) v = product (fun _ : I => v) := by
  funext x
  rw [push_apply,power_apply]
  exact Equiv.prod_comp (Fintype.equivFin I).symm (fun i => v (x i))

end LogRank.ScaleModel
