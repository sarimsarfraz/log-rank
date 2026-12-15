module
public import LogRank.InverseProduct.RookModel

/-! Increasing bijections between subsets of a finite chain. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct.Rook
open Finset
open scoped Classical Pointwise


variable {X : Type}

variable [LinearOrder X]

def Increasing (p : Rook X) : Prop :=
  ∀ ⦃x y a b : X⦄, p.run x = some a → p.run y = some b → x < y → a < b

lemma Increasing.comp {p q : Rook X} (hp : Increasing p) (hq : Increasing q) :
    Increasing (p*q) := by
  intro x y a b hx hy hl
  obtain ⟨u,hxu,hua⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨v,hyv,hvb⟩ := Option.bind_eq_some_iff.mp hy
  exact hp hua hvb (hq hxu hyv hl)

lemma Increasing.inv {p : Rook X} (hp : Increasing p) : Increasing (star p) := by
  intro x y a b hx hy hl
  rw [star_run] at hx hy
  rcases lt_trichotomy a b with h|h|h
  · exact h
  · subst b
    exact False.elim (hl.ne (Option.some.inj (hx.symm.trans hy)))
  exact False.elim (hl.asymm (hp hy hx h))

def Planar (X : Type) [LinearOrder X] := {p : Rook X // Increasing p}

instance [Fintype X] : Fintype (Planar X) := Fintype.ofInjective _ Subtype.val_injective

instance : Semigroup (Planar X) where
  mul p q := ⟨p.val*q.val,p.property.comp q.property⟩
  mul_assoc p q s := Subtype.ext (mul_assoc p.val q.val s.val)

instance : StarMul (Planar X) where
  star p := ⟨star p.val,p.property.inv⟩
  star_mul p q := Subtype.ext (star_mul p.val q.val)
  star_involutive p := Subtype.ext (star_star p.val)

def PlanarBound : Prop :=
  ∀ (X : Type) [Fintype X] [LinearOrder X] (f : Planar X → Bool),
    Protocol (fun x y => f (x*y)) (10^81 * (Nat.clog 2 (4+(table f).rank))^25)

end LogRank.InverseProduct.Rook
