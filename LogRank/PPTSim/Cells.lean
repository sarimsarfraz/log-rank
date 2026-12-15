module
public import LogRank.PPTSim.Cut

/-! A partition into cells distinguished by columns in at least one direction. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


structure Cells (f : X → Y → Bool) (S : Finset X) where
  I : Type
  [fin : Fintype I]
  cell : I → Finset X
  y : I → Y
  b : I → Bool
  each : ∀ i, (cell i).Nonempty
  inside : ∀ i, cell i ⊆ S
  small : ∀ i, 2*(cell i).card ≤ max 2 S.card
  sums : ∀ {M : Type} [AddCommMonoid M] (g : X → M), ∑ i, ∑ x ∈ cell i, g x = ∑ x ∈ S, g x
  equal : ∀ i, ∀ x ∈ cell i, f x (y i) = b i
  pair : ∀ i j, i ≠ j → (∀ x ∈ cell i, f x (y j) ≠ b j) ∨ (∀ x ∈ cell j, f x (y i) ≠ b i)

attribute [instance] Cells.fin

variable {S : Finset X} {f : X → Y → Bool}

omit [Fintype X] [Fintype Y]

lemma Distinct.mono (h : Distinct f S) {R : Finset X} (hr : R ⊆ S) : Distinct f R :=
  fun i hi j hj => h i (hr hi) j (hr hj)

def Cells.prepend (c : Cut f S) (d : Cells f c.rest) : Cells f S where
  I := Option d.I
  cell := fun i => Option.elim i c.cell d.cell
  y := fun i => Option.elim i c.y d.y
  b := fun i => Option.elim i c.b d.b
  each := by
    rintro (_|i)
    · exact c.removed
    · exact d.each i
  inside := by
    rintro (_|i)
    · exact c.cell_le
    · exact (d.inside i).trans c.rest_le
  small := by
    rintro (_|i)
    · exact c.smaller_half.trans (le_max_right _ _)
    · exact (d.small i).trans (max_le_max_left _ (card_le_card c.rest_le))
  sums g := by
    rw [Fintype.sum_option]
    exact (congrArg (fun r => ∑ i ∈ c.cell, g i + r) (d.sums g)).trans (c.sums g)
  equal := by
    rintro (_|i)
    · exact fun x hx => (mem_filter.mp (show x ∈ part S f c.y c.b from hx)).2
    · exact d.equal i
  pair := by
    have ha (i : d.I) : ∀ x ∈ d.cell i, f x c.y ≠ c.b := by
      intro x hx
      have hm : x ∈ part S f c.y (!c.b) := d.inside i hx
      rw [part_neg] at hm
      exact (mem_filter.mp hm).2
    rintro (_|i) (_|j) hn
    · exact (hn rfl).elim
    · exact Or.inr (ha j)
    · exact Or.inl (ha i)
    · exact d.pair i j (fun h => hn (congrArg _ h))

def Cells.last (f : X → Y → Bool) (x : X) (y : Y) : Cells f {x} where
  I := Unit
  cell _ := {x}
  y _ := y
  b _ := f x y
  each _ := singleton_nonempty _
  inside _ := Subset.rfl
  small := by simp
  sums := by simp
  equal := by simp
  pair := by simp

lemma Distinct.partition (h : Distinct f S) (hs : S.Nonempty) (y : Y) : Nonempty (Cells f S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hp := card_pos.mpr hs
    rcases eq_or_lt_of_le (show 1 ≤ S.card from hp) with h₁|h₁
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h₁.symm
      exact ⟨Cells.last _ x y⟩
    obtain ⟨c⟩ := h.cut h₁
    obtain ⟨d⟩ := ih _ c.strict (h.mono c.rest_le) c.remains
    exact ⟨Cells.prepend c d⟩

end LogRank.PPT.Sim
