module
public import LogRank.ScaleTerminal.Piece

/-! Concatenating heterogeneous words through the dependent sum of their positions. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Piece
variable {X I W : Type} [Fintype I] [DecidableEq I] {G : Collection X}
  {U : I → Type} (p : ∀ i, Piece G (U i))

def tensor : Piece G (∀ i, U i) where
  I := Σ i, (p i).I
  fi := inferInstance
  di := inferInstance
  a t := (p t.1).a t.2
  A := tensorMap (fun i => (p i).A) * push (Equiv.piCurry (fun i j => G.U ((p i).a j)))

lemma size_tensor : (tensor p).size = ∑ i, (p i).size := by
  change (∑ t : Σ i, (p i).I, G.weight ((p t.1).a t.2)) = _
  rw [Fintype.sum_sigma]
  rfl

lemma op_tensor [∀ i, Fintype (U i)] {r : I → ℝ} (h : ∀ i, Op (p i).A (r i)) :
    Op (tensor p).A (∏ i, r i) :=
  (Op.product h).on_right (Op.push (Equiv.piCurry _).injective)

lemma op_tensor_const [∀ i, Fintype (U i)] {B : ℝ} (h : ∀ i, Op (p i).A B) :
    Op (tensor p).A (B ^ Fintype.card I) := by
  simpa only [prod_const,card_univ] using op_tensor p (r := fun _ => B) h

lemma eval_tensor (x : X) : (tensor p).eval x = product (fun i => (p i).eval x) := by
  let e := Equiv.piCurry (fun i j => G.U ((p i).a j))
  have he : push e *ᵥ product (fun t : Σ i, (p i).I => G.u ((p t.1).a t.2) x) =
      product (fun i => product (fun j => G.u ((p i).a j) x)) := by
    funext w
    rw [push_apply,product,Fintype.prod_sigma]
    rfl
  change (tensorMap (fun i => (p i).A) * push e) *ᵥ
    product (fun t : Σ i, (p i).I => G.u ((p t.1).a t.2) x) = _
  rw [← mulVec_mulVec, he, tensorMap_apply]
  rfl

lemma poly_tensor (P : G.Form W) :
    (tensor p).poly P = product (fun i => (p i).poly P) := by
  let e := Equiv.piCurry (fun i j => G.U ((p i).a j))
  have he : polyMap (push e) (product (fun t : Σ i, (p i).I => P ((p t.1).a t.2))) =
      product (fun i => product (fun j => P ((p i).a j))) := by
    funext w
    rw [polyMap_push,product,Fintype.prod_sigma]
    rfl
  change polyMap (tensorMap (fun i => (p i).A) * push e)
    (product (fun t : Σ i, (p i).I => P ((p t.1).a t.2))) = _
  rw [polyMap_mul, he, polyMap_tensor]
  rfl

end Piece
end LogRank.ScaleTerminal
