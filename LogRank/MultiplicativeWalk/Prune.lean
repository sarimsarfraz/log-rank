module

public import LogRank.MultiplicativeWalk.Walk

/-!
# Public pruning of low-dimensional generator sides
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

variable {S A : Finset X} {q : X → Bool} {χ : I → X → Bool}

lemma Flat.restrict (h : Flat S q) (ha : A ⊆ S) : Flat A q :=
  ⟨h.choose,fun x hx => h.choose_spec x (ha hx)⟩

variable [Fintype I]

def live (χ : I → X → Bool) (S : Finset X) :=
  univ.filter fun i => ¬ Flat S (χ i)

lemma live_lt (i : I) (hi : ¬ Flat S (χ i)) (b : Bool) :
    (live χ (side S (χ i) b)).card < (live χ S).card := by
  apply card_lt_card
  refine ssubset_def.mpr ⟨?_,?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,fun h =>
      (mem_filter.mp hj).2 (h.restrict (filter_subset ..))⟩
  · intro h
    exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,hi⟩))).2
      ⟨b,fun _ hx => (mem_filter.mp hx).2⟩

def High (χ : I → X → Bool) (V : Submodule ℝ (X → ℝ)) (A : Finset X) (r : ℝ) : Prop :=
  ∀ i, ¬ Flat A (χ i) → ∀ b, r < finrank ℝ (cut V (side A (χ i) b))

/-- Use a fixed stage threshold r throughout the public pruning. A
single low side is removed per round. Its generator becomes constant on
the remaining rows, so there are at most as many rounds as generators. -/
theorem prune (χ : I → X → Bool) (V : Submodule ℝ (X → ℝ)) (r : ℝ) (S : Finset X) :
    ∃ A ⊆ S, High χ V A r ∧ ∃ D : Finset (Finset X), D.card ≤ (live χ S).card ∧
      (∀ B ∈ D, B ⊆ S ∧ (finrank ℝ (cut V B):ℝ) ≤ r) ∧
      ∀ x ∈ S, x ∈ A ∨ ∃ B ∈ D, x ∈ B := by
  by_cases hh : High χ V S r
  · exact ⟨S,Subset.rfl,hh,∅,Nat.zero_le _,by simp,fun _ hx => Or.inl hx⟩
  unfold High at hh
  push Not at hh
  obtain ⟨i,hi,b,hb⟩ := hh
  obtain ⟨A,ha,hh,D,hd,he,hD⟩ := prune χ V r (side S (χ i) (!b))
  refine ⟨A,ha.trans (filter_subset ..),hh,insert (side S (χ i) b) D,
    (card_insert_le ..).trans ((Nat.succ_le_succ hd).trans (live_lt i hi _)),?_,?_⟩
  · intro B hB
    rcases mem_insert.mp hB with rfl|hB
    · exact ⟨filter_subset ..,hb⟩
    exact ⟨(he B hB).1.trans (filter_subset ..),(he B hB).2⟩
  intro x hx
  by_cases he : χ i x = b
  · exact Or.inr ⟨_,mem_insert_self ..,mem_filter.mpr ⟨hx,he⟩⟩
  rcases hD x (mem_filter.mpr ⟨hx,Bool.eq_not_of_ne he⟩) with hx|⟨B,hB,hx⟩
  · exact Or.inl hx
  exact Or.inr ⟨B,mem_insert_of_mem hB,hx⟩
termination_by (live χ S).card
decreasing_by exact live_lt i hi _

#print axioms prune

end LogRank.MultiplicativeWalk
