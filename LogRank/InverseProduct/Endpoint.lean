module
public import LogRank.InverseProduct.Interleave
public import LogRank.InverseProduct.Order

/-! After the two endpoints are public, a single maximal group suffices. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Semigroup S] [StarMul S] [IsInverse S]


variable {e c : Idem S}

lemma transport {p q : S} (hp : src p = e) (hq : src q = e) (hd : dst p = dst q) :
    ∃ g : MaxGroup e, p * g.val = q := by
  have h₁ : p * star p * q = q := by rw [← dst_val,hd,dst_val,regular]
  have h₂ : q * star q * p = p := by rw [← dst_val,← hd,dst_val,regular]
  refine ⟨⟨star p * q,?_⟩,by change p * (star p * q) = q;rw [← mul_assoc,h₁]⟩
  rw [star_mul,star_star]
  constructor
  · rw [mul_assoc,← mul_assoc p,h₁,← src_val,hq]
  rw [mul_assoc,← mul_assoc q,h₂,← src_val,hp]

lemma factor_left {p x : S} (hp : e ≤ src p) (hx : e ≤ src x)
    (he : push p e = push x e) : ∃ g : MaxGroup e, p * e.val * g.val = x * e.val :=
  transport (by rw [src_restrict,inf_eq_left.mpr hp])
    (by rw [src_restrict,inf_eq_left.mpr hx]) he

lemma factor_right {p y : S} (hp : e ≤ src (star p)) (hy : e ≤ src (star y))
    (he : push (star p) e = push (star y) e) :
    ∃ g : MaxGroup e, g.val * (e.val*p) = e.val * y := by
  obtain ⟨g,hg⟩ := factor_left hp hy he
  refine ⟨g⁻¹,?_⟩
  simpa only [MaxGroup.inv_val,star_mul,star_star,Idem.star_fixed] using congrArg star hg

lemma factor_product (hc : c ≤ e) {x y u w : S} {g h : MaxGroup e}
    (hg : u * g.val = x * e.val) (hh : h.val * w = e.val*y) :
    u * g.val * c.val * h.val * w = x*c.val*y := by
  rw [hg,mul_assoc _ h.val,hh,mul_assoc x,le_iff'.mp hc,← mul_assoc,
    mul_assoc x,le_iff.mp hc]

variable {C : ℕ}

/-- P and Q can include arbitrary restrictions from preceding messages.
The protocol is defined on the entire input type. -/
theorem endpoint_protocol (f : S → Bool) (hb : PointBudget f C) (hc : c ≤ e) (P Q : S → Prop)
    (hp : ∀ x, P x → e ≤ src x) (hq : ∀ y, Q y → e ≤ src (star y))
    (hP : ∀ p x, P p → P x → push p e = push x e)
    (hQ : ∀ p y, Q p → Q y → push (star p) e = push (star y) e) :
    ∃ G, Protocol G C ∧ ∀ x y, P x → Q y → G x y = f (x*c.val*y) := by
  by_cases hx : ∃ x, P x
  · obtain ⟨u,hu⟩ := hx
    by_cases hy : ∃ y, Q y
    · obtain ⟨w,hw⟩ := hy
      have hx (x : S) : ∃ g : MaxGroup e, P x → u*e.val*g.val = x*e.val := by
        by_cases h : P x
        · obtain ⟨g,hg⟩ := factor_left (hp u hu) (hp x h) (hP u x hu h)
          exact ⟨g,fun _ => hg⟩
        exact ⟨1,fun h' => False.elim (h h')⟩
      have hy (y : S) : ∃ g : MaxGroup e, Q y → g.val*(e.val*w) = e.val*y := by
        by_cases h : Q y
        · obtain ⟨g,hg⟩ := factor_right (hq w hw) (hq y h) (hQ w y hw h)
          exact ⟨g,fun _ => hg⟩
        exact ⟨1,fun h' => False.elim (h h')⟩
      choose g hg using hx
      choose h hh using hy
      refine ⟨_,(hb e c (u*e.val) (e.val*w)).precomp g h,?_⟩
      intro x y hx hy
      exact congrArg f (factor_product hc (hg x hx) (hh y hy))
    exact ⟨_,.leaf false _,fun _ y _ hy' => False.elim (hy ⟨y,hy'⟩)⟩
  exact ⟨_,.leaf false _,fun x _ hx' _ => False.elim (hx ⟨x,hx'⟩)⟩

end LogRank.InverseProduct
