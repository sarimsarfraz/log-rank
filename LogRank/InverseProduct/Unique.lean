module
public import LogRank.InverseProduct.UniqueSpec

/-! Mutual inverses determine the involution and force the idempotents to commute. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Semigroup S] {x y z e d : S}


lemma Pair.symm (h : Pair x y) : Pair y x := ⟨h.2,h.1⟩

lemma Pair.idem (h : Pair x y) : x*y*(x*y) = x*y := by rw [← mul_assoc,h.1]

lemma Pair.of_idem (h : e*e = e) : Pair e e := by constructor <;> rw [h,h]

lemma Pair.corner (he : e*e = e) (hd : d*d = d) (h : Pair (e*d) x) :
    Pair (e*d) (d*x*e) := by
  have hl : e*d*d = e*d := by rw [mul_assoc,hd]
  have hr : e*(e*d) = e*d := by rw [← mul_assoc,he]
  constructor
  · rw [← mul_assoc (e*d),← mul_assoc (e*d),hl,mul_assoc _ e,hr,h.1]
  calc
    _ = d * (x * (e*(e*d)*d) * x) * e := by simp only [mul_assoc]
    _ = _ := by rw [hr,hl,h.2]

namespace UniqueInverse

variable (h : UniqueInverse S)
include h

lemma eq (ha : Pair x y) (hb : Pair x z) : y = z := (h x).unique ha hb

lemma idem_mul (he : e*e = e) (hd : d*d = d) : e*d*(e*d) = e*d := by
  obtain ⟨x,hx,_⟩ := h (e*d)
  have hc := h.eq (hx.corner he hd) hx
  have hi : x*x = x := by
    calc
      _ = (d*x*e)*(d*x*e) := by rw [hc]
      _ = d * (x*(e*d)*x) * e := by simp only [mul_assoc]
      _ = x := by rw [hx.2,hc]
  rwa [h.eq hx.symm (Pair.of_idem hi)]

lemma commute (he : e*e = e) (hd : d*d = d) : e*d = d*e := by
  have hs := h.idem_mul he hd
  have ht := h.idem_mul hd he
  apply h.eq (Pair.of_idem hs)
  constructor
  · calc
      _ = e*(d*d)*(e*e)*d := by simp only [mul_assoc]
      _ = e*d := by rw [hd,he];simpa only [mul_assoc] using hs
  calc
    _ = d*(e*e)*(d*d)*e := by simp only [mul_assoc]
    _ = d*e := by rw [hd,he];simpa only [mul_assoc] using ht

lemma reverse {u v : S} (hx : Pair x u) (hy : Pair y v) :
    (x*y) * (v*u) * (x*y) = x*y := by
  calc
    _ = x*((y*v)*(u*x))*y := by simp only [mul_assoc]
    _ = x*((u*x)*(y*v))*y := by rw [h.commute hy.idem hx.symm.idem]
    _ = (x*u*x)*(y*v*y) := by simp only [mul_assoc]
    _ = x*y := by rw [hx.1,hy.1]

def inv (x : S) := (h x).exists.choose

lemma inv_pair (x : S) : Pair x (h.inv x) := (h x).exists.choose_spec

lemma inv_inv (x : S) : h.inv (h.inv x) = x :=
  h.eq (h.inv_pair _) (h.inv_pair x).symm

lemma inv_mul (x y : S) : h.inv (x*y) = h.inv y * h.inv x :=
  h.eq (h.inv_pair _) ⟨h.reverse (h.inv_pair x) (h.inv_pair y),
    h.reverse (h.inv_pair y).symm (h.inv_pair x).symm⟩

@[instance_reducible] def structureOn : StarMul S where
  star := h.inv
  star_involutive := h.inv_inv
  star_mul := h.inv_mul

theorem laws : let _ := h.structureOn; IsInverse S := by
  let _ := h.structureOn
  exact {
    regular := fun x => (h.inv_pair x).1
    fixed := fun e he => h.eq (h.inv_pair e) (Pair.of_idem he)
    commute := fun _ _ he hd => h.commute he hd }

end UniqueInverse

variable [StarMul S] [IsInverse S]

lemma Pair.unique (hy : Pair x y) (hz : Pair x z) : y = z := by
  have h₁ := IsInverse.commute _ _ hy.symm.idem hz.symm.idem
  have h₂ := IsInverse.commute _ _ hy.idem hz.idem
  calc
    y = y*(x*z*x)*y := by rw [hz.1,hy.2]
    _ = (y*x)*(z*x)*y := by simp only [mul_assoc]
    _ = (z*x)*(y*x)*y := by rw [h₁]
    _ = z*x*y := by rw [mul_assoc,hy.2]
    _ = z*(x*z)*(x*y) := by rw [← mul_assoc z x,hz.2,mul_assoc]
    _ = z*((x*y)*(x*z)) := by rw [mul_assoc,h₂]
    _ = z*(x*y*x)*z := by simp only [mul_assoc]
    _ = z := by rw [hy.1,hz.2]

lemma star_pair (x : S) : Pair x (star x) := ⟨regular x,regular_star x⟩

theorem unique_inverse (S : Type) [Semigroup S] [StarMul S] [IsInverse S] :
    UniqueInverse S :=
  fun x => ⟨star x,star_pair x,fun _ h => h.unique (star_pair x)⟩

omit [StarMul S] [IsInverse S] in
theorem unique_iff (S : Type) [Semigroup S] :
    UniqueInverse S ↔ ∃ (_ : StarMul S), IsInverse S :=
  ⟨fun h => ⟨h.structureOn,h.laws⟩,by
    rintro ⟨_,_⟩
    exact unique_inverse S⟩

lemma MaxGroup.member {e : Idem S} (x : MaxGroup e) : InGroup e.val x.val :=
  ⟨x.right,x.left,star x.val,x.dst,x.src⟩

theorem max_embedding (e : Idem S) : MaxEmbedding (fun x : MaxGroup e => x.val) := by
  refine ⟨fun _ _ hx => MaxGroup.ext hx,fun _ _ => rfl,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩
    exact x.member
  change InGroup e.val x → _
  rintro ⟨hx,hx',y,h₁,h₂⟩
  have hl : x*(e.val*y) = e.val := by rw [← mul_assoc,hx,h₁]
  have hr : e.val*y*x = e.val := by rw [mul_assoc,h₂,e.sq]
  have hp : Pair x (e.val*y) :=
    ⟨by rw [hl,hx'],by rw [hr,← mul_assoc,e.sq]⟩
  have he := (star_pair x).unique hp
  exact ⟨⟨x,by rw [he]; exact ⟨hr,hl⟩⟩,rfl⟩

end LogRank.InverseProduct
