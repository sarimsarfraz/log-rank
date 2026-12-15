module
public import LogRank.ClassicalDegree.Order

/-!
# The fixed field of an involution

Two explicit fixed-field traces separate elements of the extension.
A nonzero skew element exists even in characteristic two. Both facts
follow from the choice of a single nonfixed field element.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]


def fixed (σ : F →+* F) : Subfield F where
  carrier := {x | σ x = x}
  zero_mem' := map_zero _
  one_mem' := map_one _
  add_mem' {x y} hx hy := (map_add σ x y).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' {x y} hx hy := (map_mul σ x y).trans (congrArg₂ (· * ·) hx hy)
  neg_mem' {x} hx := (map_neg σ x).trans (congrArg Neg.neg hx)
  inv_mem' {x} hx := (map_inv₀ σ x).trans (congrArg Inv.inv hx)

variable {σ : F →+* F} (hs : Function.Involutive σ) (hn : σ ≠ RingHom.id F)

lemma moved : σ ≠ RingHom.id F → ∃ a, σ a ≠ a := by
  intro h
  by_contra! hh
  exact h (RingHom.ext hh)

include hs hn

lemma fixed_size [Finite F] : Nat.card F ≤ Nat.card (fixed σ)^2 := by
  obtain ⟨a,ha⟩ := moved hn
  let tr : F → fixed σ := fun x => ⟨x + σ x,by
    change σ (x + σ x) = _
    rw [map_add,hs x,add_comm]⟩
  let f := fun x => (tr x,tr (a*x))
  have hi : Function.Injective f := by
    intro x y h
    have h₁ : x + σ x = y + σ y := congrArg (fun p : fixed σ × fixed σ => p.1.val) h
    have h₂ : a*x + σ (a*x) = a*y + σ (a*y) :=
      congrArg (fun p : fixed σ × fixed σ => p.2.val) h
    rw [map_mul,map_mul] at h₂
    apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
    linear_combination σ a * h₁ - h₂
  rw [pow_two,← Nat.card_prod]
  exact Nat.card_le_card_of_injective f hi

lemma skew_scale (c : F) : ∃ d : F, d ≠ 0 ∧ σ (c*d) = -(c*d) := by
  by_cases hc : c = 0
  · exact ⟨1,one_ne_zero,by simp [hc]⟩
  obtain ⟨a,ha⟩ := moved hn
  refine ⟨(σ a - a) / c,div_ne_zero (sub_ne_zero.mpr ha) hc,?_⟩
  rw [mul_div_cancel₀ _ hc,map_sub,hs a,neg_sub]

end LogRank.ClassicalDegree
