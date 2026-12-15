module
public import LogRank.ProductSpec

/-! Finite inverse semigroup products and the maximal group at an idempotent. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


/-- StarMul supplies an involution reversing products. -/
class IsInverse (S : Type) [Semigroup S] [StarMul S] : Prop where
  regular (x : S) : x * star x * x = x
  fixed (e : S) : e * e = e → star e = e
  commute (e d : S) : e * e = e → d * d = d → e * d = d * e

def Idem (S : Type) [Semigroup S] := {e : S // e * e = e}

variable {S : Type} [Semigroup S]

instance [Fintype S] : Fintype (Idem S) := Fintype.ofInjective _ Subtype.val_injective

@[ext] lemma Idem.ext {a b : Idem S} (h : a.val = b.val) : a = b := Subtype.ext h

@[simp] lemma Idem.sq (a : Idem S) : a.val * a.val = a.val := a.property

variable [StarMul S] [IsInverse S]

@[simp] lemma Idem.star_fixed (a : Idem S) : star a.val = a.val :=
  IsInverse.fixed a.val a.sq

lemma Idem.comm (a b : Idem S) : a.val * b.val = b.val * a.val :=
  IsInverse.commute a.val b.val a.sq b.sq

@[simp] lemma regular (x : S) : x * star x * x = x := IsInverse.regular x

@[simp] lemma regular_left (x : S) : x * (star x * x) = x := by
  rw [← mul_assoc,regular]

@[simp] lemma regular_star (x : S) : star x * x * star x = star x := by
  simpa only [star_star] using regular (star x)

def src (x : S) : Idem S :=
  ⟨star x * x,by rw [← mul_assoc,regular_star]⟩

def dst (x : S) : Idem S :=
  ⟨x * star x,by rw [← mul_assoc,regular]⟩

@[simp] lemma src_val (x : S) : (src x).val = star x * x := rfl
@[simp] lemma dst_val (x : S) : (dst x).val = x * star x := rfl

@[simp] lemma src_star (x : S) : src (star x) = dst x := by
  ext
  simp

@[simp] lemma dst_star (x : S) : dst (star x) = src x := by
  ext
  simp

/-- The maximal subgroup at e, with identity e. -/
def MaxGroup (e : Idem S) := {x : S // star x * x = e.val ∧ x * star x = e.val}

variable {e : Idem S}

omit [IsInverse S] in
@[ext] lemma MaxGroup.ext {x y : MaxGroup e} (h : x.val = y.val) : x = y := Subtype.ext h

omit [IsInverse S] in
lemma MaxGroup.src (x : MaxGroup e) : star x.val * x.val = e.val := x.property.1
omit [IsInverse S] in
lemma MaxGroup.dst (x : MaxGroup e) : x.val * star x.val = e.val := x.property.2

@[simp] lemma MaxGroup.right (x : MaxGroup e) : x.val * e.val = x.val :=
  (congrArg (x.val * ·) x.src.symm).trans (regular_left x.val)

@[simp] lemma MaxGroup.left (x : MaxGroup e) : e.val * x.val = x.val :=
  (congrArg (· * x.val) x.dst.symm).trans (regular x.val)

instance : Group (MaxGroup e) where
  mul x y := ⟨x.val*y.val,by
    rw [star_mul]
    constructor
    · rw [← mul_assoc,mul_assoc (star y.val),x.src,mul_assoc,y.left,y.src]
    · rw [← mul_assoc,mul_assoc x.val,y.dst,x.right,x.dst]⟩
  one := ⟨e.val,by simp⟩
  inv x := ⟨star x.val,by simp [x.src,x.dst]⟩
  one_mul x := MaxGroup.ext x.left
  mul_one x := MaxGroup.ext x.right
  mul_assoc x y z := MaxGroup.ext (mul_assoc x.val y.val z.val)
  inv_mul_cancel x := MaxGroup.ext x.src

instance [Fintype S] : Fintype (MaxGroup e) := Fintype.ofInjective _ Subtype.val_injective

@[simp] lemma MaxGroup.mul_val (x y : MaxGroup e) : (x*y).val = x.val*y.val := rfl
@[simp] lemma MaxGroup.one_val : (1:MaxGroup e).val = e.val := rfl
@[simp] lemma MaxGroup.inv_val (x : MaxGroup e) : (x⁻¹).val = star x.val := rfl

end LogRank.InverseProduct
