module
public import LogRank.InverseProduct.Rook
public import LogRank.InverseProduct.PlanarModel
public import Mathlib.Order.Preorder.Finite

/-! An increasing permutation of a finite chain is the identity, so all maximal groups are trivial. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct.Rook
open Finset
open scoped Classical Pointwise


variable {X : Type}

variable [LinearOrder X]

instance : IsInverse (Planar X) where
  regular p := Subtype.ext (regular p.val)
  fixed e he := Subtype.ext (IsInverse.fixed e.val (congrArg Subtype.val he))
  commute e d he hd :=
    Subtype.ext (IsInverse.commute e.val d.val (congrArg Subtype.val he) (congrArg Subtype.val hd))

instance {e : Idem (Rook X)} : LinearOrder (Dom e) :=
  inferInstanceAs (LinearOrder {x : X // e.val.run x = some x})

lemma trivial [Fintype X] {e : Idem (Rook X)} (g : MaxGroup e) (h : Increasing g.val) :
    g = 1 := by
  have hs : StrictMono (act g) := by
    intro x y hxy
    exact h (run_act g x) (run_act g y) hxy
  apply (symmetric e).injective
  rw [map_one]
  exact Equiv.ext (congrFun hs.eq_id)

def forget (e : Idem (Planar X)) : Idem (Rook X) :=
  ⟨e.val.val,congrArg Subtype.val e.sq⟩

def view {e : Idem (Planar X)} (g : MaxGroup e) : MaxGroup (forget e) :=
  ⟨g.val.val,congrArg Subtype.val g.src,congrArg Subtype.val g.dst⟩

theorem max_trivial [Fintype X] (e : Idem (Planar X)) : Subsingleton (MaxGroup e) := by
  have he (g : MaxGroup e) : view g = 1 := trivial (view g) g.val.property
  exact ⟨fun g k => MaxGroup.ext (Subtype.ext
    (congrArg (fun x : MaxGroup (forget e) => x.val) ((he g).trans (he k).symm)))⟩

theorem planar (ha : Aperiodic) : PlanarBound :=
  fun X _ _ => ha (Planar X) max_trivial

end LogRank.InverseProduct.Rook
