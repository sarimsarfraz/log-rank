module
public import LogRank.InverseProduct.Local

/-! The idempotents ordered by absorption and their conjugation maps. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Semigroup S] [StarMul S] [IsInverse S]


instance : SemilatticeInf (Idem S) where
  le a b := a.val*b.val = a.val
  le_refl a := a.sq
  le_trans a b c h k := by
    change a.val*b.val = a.val at h
    change b.val*c.val = b.val at k
    exact (congrArg (· * c.val) h.symm).trans (by rw [mul_assoc,k,h])
  le_antisymm a b h k := Idem.ext (h.symm.trans ((a.comm b).trans k))
  inf a b := ⟨a.val*b.val,by
    rw [← mul_assoc,a.comm b,mul_assoc b.val,a.sq,b.comm a,mul_assoc,b.sq]⟩
  inf_le_left a b := by
    change a.val * b.val * a.val = a.val * b.val
    rw [a.comm,mul_assoc,a.sq]
  inf_le_right a b := by
    change a.val * b.val * b.val = a.val * b.val
    rw [mul_assoc,b.sq]
  le_inf a b c h k := by
    change a.val * (b.val * c.val) = a.val
    change a.val * b.val = a.val at h
    rw [← mul_assoc,h]
    exact k

lemma le_iff {a b : Idem S} : a ≤ b ↔ a.val * b.val = a.val := Iff.rfl

lemma le_iff' {a b : Idem S} : a ≤ b ↔ b.val * a.val = a.val := by rw [le_iff,a.comm]

@[simp] lemma inf_val (a b : Idem S) : (a ⊓ b).val = a.val * b.val := rfl

def push (x : S) (a : Idem S) : Idem S := dst (x*a.val)

lemma push_val (x : S) (a : Idem S) : (push x a).val = x * a.val * star x := by
  simp only [push,dst_val,star_mul,Idem.star_fixed]
  rw [← mul_assoc,mul_assoc x,a.sq]

lemma push_mul (x : S) (a : Idem S) : (push x a).val * x = x * a.val := by
  rw [push_val,mul_assoc]
  change x * a.val * (src x).val = x * a.val
  rw [mul_assoc,a.comm,← mul_assoc,src_val,regular_left]

lemma src_restrict (x : S) (a : Idem S) : src (x * a.val) = a ⊓ src x := by
  apply Idem.ext
  rw [src_val,star_mul,a.star_fixed,← mul_assoc,mul_assoc a.val]
  change a.val * (src x).val * a.val = (a ⊓ src x).val
  rw [← inf_val,← inf_val,inf_assoc,inf_comm (src x),← inf_assoc,inf_idem]

lemma dst_restrict (x : S) (a : Idem S) : dst (a.val*x) = a ⊓ dst x := by
  rw [← src_star,star_mul,a.star_fixed,src_restrict,src_star]

lemma push_back (x : S) (a : Idem S) : push (star x) (push x a) = a ⊓ src x := by
  apply Idem.ext
  rw [push_val,star_star,mul_assoc,push_mul,← mul_assoc,inf_val,a.comm,src_val]

lemma push_le (x : S) (a : Idem S) : push x a ≤ dst x := by
  rw [le_iff,dst_val,← mul_assoc,push_mul,push_val]

lemma push_mono (x : S) {a b : Idem S} (h : a ≤ b) : push x a ≤ push x b := by
  rw [le_iff,push_val x b,← mul_assoc,← mul_assoc,push_mul,mul_assoc x,le_iff.mp h,push_val]

lemma push_le_iff (x : S) {a : Idem S} (ha : a ≤ src x) (b : Idem S) :
    push x a ≤ b ↔ a ≤ push (star x) b := by
  constructor
  · intro h
    simpa only [push_back,inf_eq_left.mpr ha] using push_mono (star x) h
  intro h
  have hh := push_mono x h
  have h' : push x (push (star x) b) ≤ b := by
    simpa only [star_star,push_back] using
      (show push (star (star x)) (push (star x) b) ≤ b by rw [push_back];exact inf_le_left)
  exact hh.trans h'

lemma push_injective (x : S) {a b : Idem S} (ha : a ≤ src x) (hb : b ≤ src x)
    (h : push x a = push x b) : a = b := by
  simpa only [push_back,inf_eq_left.mpr ha,inf_eq_left.mpr hb] using
    congrArg (push (star x)) h

end LogRank.InverseProduct
