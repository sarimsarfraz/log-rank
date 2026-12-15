module
public import LogRank.Coordinate.Reads

/-! A record may be retyped to its actual range. -/
@[expose] public section
noncomputable section
namespace LogRank.Coordinate
open Finset Module Charts
open scoped Classical

variable {G H A B : Type} [Group G] [Group H] {d e M : ℕ}

lemma Reads.range {f : G → A} (h : Reads M d f) :
    Reads M d (Set.rangeFactorization f) := by
  let r : A → Set.range f := fun a =>
    if ha : a ∈ Set.range f then ⟨a,ha⟩ else ⟨f 1,Set.mem_range_self 1⟩
  have he : (fun g => r (f g)) = Set.rangeFactorization f := by
    funext g
    exact Subtype.ext (by simp [r,Set.rangeFactorization])
  exact he ▸ h.map r

lemma Reads.of_fiber {f : G → A} (h : Reads M d f) (F : G → B)
    (hf : ∀ x y, f x = f y → F x = F y) : Reads M d F := by
  choose r hr using fun x : Set.range f => x.property
  have he : F = fun g => F (r (Set.rangeFactorization f g)) :=
    funext fun x => hf _ _ (hr (Set.rangeFactorization f x)).symm
  exact he.symm ▸ h.range.map (fun x => F (r x))

end LogRank.Coordinate
