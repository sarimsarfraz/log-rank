module
public import LogRank.InverseProduct.Interleave
public import Mathlib.Algebra.Group.WithOne.Defs

/-! Adjoining one adds at most one row and one column, and only a trivial maximal group. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


variable {S : Type} [Semigroup S]

scoped instance [Fintype S] : Fintype (WithOne S) :=
  inferInstanceAs (Fintype (Option S))

scoped instance [StarMul S] : StarMul (WithOne S) where
  star := WithOne.recOneCoe 1 (fun x : S => ↑(star x))
  star_involutive x := by
    cases x using WithOne.recOneCoe with
    | one => rfl
    | coe a => exact congrArg WithOne.coe (star_star a)
  star_mul x y := by
    cases x using WithOne.recOneCoe with
    | one => simp
    | coe a =>
      cases y using WithOne.recOneCoe with
      | one => simp
      | coe b => exact congrArg WithOne.coe (star_mul a b)

@[simp] lemma star_coe [StarMul S] (x : S) :
    star (x:WithOne S) = ↑(star x) := rfl

scoped instance [StarMul S] [IsInverse S] : IsInverse (WithOne S) where
  regular x := by
    cases x using WithOne.recOneCoe with
    | one => simp
    | coe a => simpa only [star_coe,← WithOne.coe_mul] using congrArg WithOne.coe (regular a)
  fixed e h := by
    cases e using WithOne.recOneCoe with
    | one => exact star_one _
    | coe a => exact congrArg WithOne.coe (IsInverse.fixed a (WithOne.coe_injective h))
  commute e d he hd := by
    cases e using WithOne.recOneCoe with
    | one => simp
    | coe a =>
      cases d using WithOne.recOneCoe with
      | one => simp
      | coe b =>
        exact congrArg WithOne.coe (IsInverse.commute a b
          (WithOne.coe_injective he) (WithOne.coe_injective hd))

def extend (f : S → Bool) : WithOne S → Bool := WithOne.recOneCoe false f

omit [Semigroup S] in
@[simp] lemma extend_coe (f : S → Bool) (x : S) : extend f x = f x := rfl

variable [Fintype S]

theorem extend_rank (f : S → Bool) : (table (extend f)).rank ≤ (table f).rank + 2 := by
  obtain ⟨z,w,hw⟩ := encoded_expansion sign f
  let r := (table f).rank
  apply Products.Separated.rank_le
  refine Products.separated_of (ι := Fin r ⊕ Bool) (by simp [r])
    (fun x => Sum.elim
      (fun i => WithOne.recOneCoe 0 (fun a => w a i) x)
      (fun b => if b then WithOne.recOneCoe 1 (fun _ => 0) x
        else WithOne.recOneCoe 0 (fun a => sign (f a)) x))
    (fun y => Sum.elim
      (fun i => WithOne.recOneCoe 0 (fun a => sign (f (z i * a))) y)
      (fun b => if b then sign (extend f y) else WithOne.recOneCoe 1 (fun _ => 0) y)) ?_
  intro x y
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  cases x using WithOne.recOneCoe <;> cases y using WithOne.recOneCoe <;>
    simp [table,← WithOne.coe_mul]
  exact hw _ _

variable [StarMul S] [IsInverse S]

def embedIdem (e : Idem S) : Idem (WithOne S) :=
  ⟨↑e.val,by rw [← WithOne.coe_mul,e.sq]⟩

def embed (e : Idem S) : MaxGroup e →* MaxGroup (embedIdem e) where
  toFun x := ⟨↑x.val,by simp only [star_coe,← WithOne.coe_mul,x.src,x.dst];exact ⟨rfl,rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype S] in
lemma embed_surjective (e : Idem S) : Function.Surjective (embed e) := by
  rintro ⟨x,hx,hy⟩
  change star x*x = (e.val:WithOne S) at hx
  change x*star x = (e.val:WithOne S) at hy
  cases x using WithOne.recOneCoe with
  | one => simp at hx
  | coe a => exact ⟨⟨a,WithOne.coe_injective hx,WithOne.coe_injective hy⟩,rfl⟩

omit [Fintype S] [IsInverse S] in
/-- The added idempotent has a one-element group. -/
lemma top_subsingleton (e : Idem (WithOne S)) (he : e.val = 1) :
    Subsingleton (MaxGroup e) := by
  have h (x : MaxGroup e) : x.val = 1 := by
    obtain ⟨a,hx,_⟩ := x
    have ht := hx.trans he
    cases a using WithOne.recOneCoe with
    | one => rfl
    | coe a => exact False.elim (WithOne.coe_ne_one (a := star a * a) ht)
  exact ⟨fun a b => MaxGroup.ext ((h a).trans (h b).symm)⟩

/-- Replace an adjoined unit by the identity of the chosen group
when the neighboring input comes from that group. -/
def restore (e : Idem S) : WithOne S → S := WithOne.recOneCoe e.val id

omit [Fintype S] in
lemma restore_left {e : Idem S} (g : MaxGroup e) (u : WithOne S) :
    u * g.val = ↑(restore e u * g.val) := by
  cases u using WithOne.recOneCoe with
  | one => rw [one_mul,show restore e 1 = e.val from rfl,g.left]
  | coe x => rfl

omit [Fintype S] in
lemma restore_right {e : Idem S} (g : MaxGroup e) (u : WithOne S) :
    (g.val:WithOne S) * u = ↑(g.val * restore e u) := by
  cases u using WithOne.recOneCoe with
  | one => rw [mul_one,show restore e 1 = e.val from rfl,g.right]
  | coe x => rfl

def restoreIdem (e : Idem S) (c : Idem (WithOne S)) : Idem S := by
  refine ⟨restore e c.val,?_⟩
  obtain ⟨x,hx⟩ := c
  cases x using WithOne.recOneCoe with
  | one => exact e.sq
  | coe a => exact WithOne.coe_injective hx

omit [Fintype S] in
lemma PointBudget.adjoin {f : S → Bool} {C : ℕ} (h : PointBudget f C) :
    PointBudget (extend f) C := by
  rintro ⟨d,hd⟩ z u w
  let c := z.val
  cases d using WithOne.recOneCoe with
  | one =>
    let e : Idem (WithOne S) := ⟨1,hd⟩
    let _ := top_subsingleton e rfl
    let F (g k : MaxGroup e) := extend f (u*g.val*c*k.val*w)
    have he : F = fun _ _ => F 1 1 := funext fun g =>
      funext fun k => congrArg₂ F (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    change Protocol F C
    rw [he]
    exact .leaf _ _
  | coe d =>
    let e : Idem S := ⟨d,WithOne.coe_injective hd⟩
    let p := Function.surjInv (embed_surjective e)
    have hp (g : MaxGroup (embedIdem e)) : g.val = ((p g).val:WithOne S) := by
      exact congrArg Subtype.val (Function.surjInv_eq (embed_surjective e) g).symm
    change Protocol (fun g k : MaxGroup (embedIdem e) => extend f (u*g.val*c*k.val*w)) C
    have hm (g k : MaxGroup (embedIdem e)) :
        u*g.val*c*k.val*w =
          ↑(restore e u * (p g).val * restore e c * (p k).val * restore e w) := by
      rw [hp g,hp k,mul_assoc _ _ w,restore_right,mul_assoc u,restore_right]
      rw [WithOne.coe_mul (p g).val,← mul_assoc,restore_left,← WithOne.coe_mul,
        ← WithOne.coe_mul,mul_assoc _ (p k).val]
    simp_rw [hm,extend_coe]
    exact (h e (restoreIdem e z) (restore e u) (restore e w)).precomp p p

end LogRank.InverseProduct
