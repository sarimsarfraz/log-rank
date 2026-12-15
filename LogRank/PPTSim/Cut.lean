module
public import LogRank.PPTSim.Ordered

/-! Removing a smaller decision class from a set of distinct rows. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable {S : Finset X} {f : X → Y → Bool}

def Distinct (f : X → Y → Bool) (S : Finset X) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j

def part (S : Finset X) (f : X → Y → Bool) (y : Y) (b : Bool) :=
  S.filter fun x => f x y = b

structure Cut (f : X → Y → Bool) (S : Finset X) where
  y : Y
  b : Bool
  removed : (part S f y b).Nonempty
  remains : (part S f y (!b)).Nonempty
  smaller : (part S f y b).card ≤ (part S f y (!b)).card

omit [Fintype X] [Fintype Y]

lemma part_neg (S : Finset X) (f : X → Y → Bool) (y : Y) (b : Bool) :
    part S f y (!b) = S.filter (fun x => f x y ≠ b) := by
  ext x
  rw [part,mem_filter,mem_filter]
  cases f x y <;> cases b <;> simp

lemma Distinct.cut (h : Distinct f S) (hn : 1 < S.card) : Nonempty (Cut f S) := by
  obtain ⟨i,hi,j,hj,he⟩ := one_lt_card.mp hn
  have hd : ∃ y, f i y ≠ f j y := by
    by_contra! hc
    exact he (h i hi j hj (funext hc))
  obtain ⟨y,hij⟩ := hd
  let b := f i y
  have h₁ : (part S f y b).Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have h₂ : (part S f y (!b)).Nonempty := by
    rw [part_neg]
    exact ⟨j,mem_filter.mpr ⟨hj,Ne.symm hij⟩⟩
  rcases le_total (part S f y b).card (part S f y (!b)).card with hl|hl
  · exact ⟨y,b,h₁,h₂,hl⟩
  · exact ⟨y,!b,h₂,by simpa only [Bool.not_not] using h₁,by simpa only [Bool.not_not] using hl⟩

namespace Cut
variable (c : Cut f S)

def cell := part S f c.y c.b
def rest := part S f c.y (!c.b)

lemma cell_le : c.cell ⊆ S := filter_subset _ _
lemma rest_le : c.rest ⊆ S := filter_subset _ _
lemma adds : c.cell.card + c.rest.card = S.card := by
  rw [rest,part_neg]
  exact card_filter_add_card_filter_not _

lemma sums {M : Type} [AddCommMonoid M] (g : X → M) :
    ∑ i ∈ c.cell, g i + ∑ j ∈ c.rest, g j = ∑ i ∈ S, g i := by
  rw [rest,part_neg]
  exact sum_filter_add_sum_filter_not _ _ _

lemma smaller_half : 2*c.cell.card ≤ S.card := by
  have hh : c.cell.card ≤ c.rest.card := c.smaller
  have := c.adds
  omega

lemma strict : c.rest ⊂ S := by
  have h : 0 < c.cell.card := card_pos.mpr c.removed
  have := c.adds
  exact ⟨c.rest_le,fun he => by have := card_le_card he; omega⟩

end Cut

end LogRank.PPT.Sim
