module
public import LogRank.Chief.Complement

/-!
# Constructing all complementary constraints at once

The threshold for treating an entire layer as small in C may be
larger than the threshold allowed in a residual argument. Therefore
we choose outer constraints also on unselected layers whenever the
smaller bound is unavailable.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G : Type} [Group G] {B b : ℝ}

/-- Normal series with a concrete quotient model at each level. -/
structure Chain (G : Type) [Group G] where
  depth : ℕ
  N : ℕ → Subgroup G
  bottom : N 0 = ⊥
  top : N depth = ⊤
  Q : ℕ → Type
  [groupQ : ∀ i, Group (Q i)]
  p : ∀ i, N (i+1) →* Q i
  layer : ∀ i, Factor (N i) (N (i+1)) (p i)

attribute [instance] Chain.groupQ

/-- Every unselected layer is small at parameter B. At the possibly
smaller b, a layer with no such bound must admit the outer action. -/
structure Plan (A : Chain G) (B b : ℝ) where
  large : ℕ → Prop
  small : ∀ i < A.depth, ¬ large i → Sections.Small (A.Q i) B
  control : ∀ i < A.depth, (¬ large i ∧ Sections.Small (A.Q i) b) ∨ AdmitsOuter (A.Q i)

namespace Chain

variable (A : Chain G)

def W (i : ℕ) : Subgroup (MulAut (A.Q i)) :=
  if h : AdmitsOuter (A.Q i) then h.choose else ⊤

theorem splits (i : ℕ) : Splits (A.W i) := by
  unfold W
  split
  next h => exact h.choose_spec.1
  exact splits_top

theorem outer {i : ℕ} (h : AdmitsOuter (A.Q i)) : Outer (A.W i) := by
  rw [W,dite_eq_left h]
  exact h.choose_spec.2

end Chain

namespace Plan

variable {A : Chain G} (P : Plan A B b)

def series : Series G B where
  depth := A.depth
  N := A.N
  monotone := monotone_nat_of_le_succ (fun i => (A.layer i).le)
  normal i := (A.layer i).lower
  bottom := A.bottom
  top := A.top
  Q := A.Q
  p := A.p
  surjective i := (A.layer i).onto
  ker i := (A.layer i).ker
  large := P.large
  small := P.small
  K i := (A.layer i).complement (A.W i)
  base i := (A.layer i).base _
  adjust i := (A.layer i).adjust (A.splits i)
  separate i hi hl := (A.layer i).separate
    (A.outer ((P.control i hi).resolve_left (fun h => h.1 hl)))

theorem protect {j : ℕ} (hj : j ≤ A.depth) : P.series.Protected j b := by
  intro i hi
  rcases P.control i (hi.trans_le hj) with h|h
  · exact Or.inl h.2
  refine Or.inr ?_
  intro g hg L hL x he
  exact @Factor.protect _ _ _ _ _ _ _ (A.layer i) _ (A.outer h) g hg L hL x he

end Plan

end LogRank.Chief
