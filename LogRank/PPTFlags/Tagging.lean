module
public import LogRank.PPTFlags.Operations
public import LogRank.PPTFlags.Pad

/-! Splitting classical flags off from all physical coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}

def unzip (B S : X → Type) : Coords (Flagged B) S ≃ Coords B S × Mask S where
  toFun x := (fun j s => (x j s).1,fun j s => (x j s).2)
  invFun p := fun j s => (p.1 j s,p.2 j s)
  left_inv _ := rfl
  right_inv _ := rfl

def unwrap (A : Type) (B S : X → Type) : System A (Flagged B) S ≃ System A B S × Mask S :=
  ((Equiv.refl A).prodCongr (unzip B S)).trans (Equiv.prodAssoc _ _ _).symm

def data (x : System A (Flagged B) S) : System A B S := (unwrap A B S x).1

def bits (x : System A (Flagged B) S) : Mask S := (unwrap A B S x).2

def put (z : Mask S) (x : System A B S) : System A (Flagged B) S :=
  (unwrap A B S).symm (x,z)

lemma put_data (x : System A (Flagged B) S) : put (bits x) (data x) = x := rfl

lemma bits_put (z : Mask S) (x : System A B S) : bits (put z x) = z := rfl

lemma data_put (z : Mask S) (x : System A B S) : data (put z x) = x := rfl

def bitFlip (z : Bool) (b : Flags.Site A) : Flags.Site A :=
  if z then Flags.flip A b else b

lemma bitFlip_twice (z : Bool) (b : Flags.Site A) : bitFlip z (bitFlip z b) = b := by
  cases z <;> simp [bitFlip,Flags.flip_flip]

def flip (A : Type) (B : X → Type) (z : Mask S) : Equiv.Perm (System A (Flagged B) S) where
  toFun x := (x.1,fun j s => bitFlip (z j s) (x.2 j s))
  invFun x := (x.1,fun j s => bitFlip (z j s) (x.2 j s))
  left_inv _ := Prod.ext rfl (funext fun _ => funext fun _ => bitFlip_twice _ _)
  right_inv _ := Prod.ext rfl (funext fun _ => funext fun _ => bitFlip_twice _ _)

lemma flip_flip (z : Mask S) (x : System A (Flagged B) S) :
    flip A B z (flip A B z x) = x := (flip A B z).left_inv _

lemma flip_apply (z : Mask S) (x : System A (Flagged B) S) (j : X) (s : S j) :
    (flip A B z x).2 j s = if z j s then Flags.flip (B j) (x.2 j s) else x.2 j s := rfl

lemma data_flip (z : Mask S) (x : System A (Flagged B) S) :
    data (flip A B z x) = data x := by
  refine Prod.ext rfl ?_
  funext j s
  change (bitFlip (z j s) _).1 = _
  cases hz : z j s <;> rfl

lemma bits_flip (z : Mask S) (x : System A (Flagged B) S) :
    bits (flip A B z x) = toggle (bits x) z := by
  funext j s
  change (bitFlip (z j s) (x.2 j s)).2 = xor (x.2 j s).2 (z j s)
  cases hz : z j s <;> simp [bitFlip,Flags.flip]

lemma bits_flip_eq (z : Mask S) (x y : System A (Flagged B) S) :
    bits (flip A B z x) = bits (flip A B z y) ↔ bits x = bits y := by
  rw [bits_flip,bits_flip]
  have h (w : Mask S) : toggle (toggle w z) z = w := by
    funext j s
    cases he : z j s <;> simp [toggle,he]
  exact ⟨fun he => (h _).symm.trans
    ((congrArg (fun w => toggle w z) he).trans (h _)),fun he => he ▸ rfl⟩

lemma data_mix (z : Mask S) (x y : System A (Flagged B) S) :
    data (mix z x y) = mix z (data x) (data y) := by
  refine Prod.ext rfl ?_
  funext j s
  change (if z j s then y.2 j s else x.2 j s).1 = if z j s then _ else _
  split <;> rfl

lemma bits_mix_eq (z : Mask S) (x y : System A (Flagged B) S) :
    bits (mix z x y) = bits (mix z y x) ↔ bits x = bits y := by
  simp only [funext_iff]
  refine forall_congr' fun j => forall_congr' fun s => ?_
  change (if z j s then y.2 j s else x.2 j s).2 =
    (if z j s then x.2 j s else y.2 j s).2 ↔ (x.2 j s).2 = (y.2 j s).2
  split
  · exact eq_comm
  · rfl

lemma bits_mix {x y : System A (Flagged B) S} (h : bits x = bits y) (z : Mask S) :
    bits (mix z x y) = bits x := by
  funext j s
  change (if z j s then y.2 j s else x.2 j s).2 = _
  split
  · exact (congrFun (congrFun h j) s).symm
  · rfl

end LogRank.PPT.Sites

