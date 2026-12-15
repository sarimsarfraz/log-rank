module

public import LogRank.Trace.Rank

/-!
# Rank reduction by public elimination of traces
-/

@[expose] public section
noncomputable section
namespace LogRank.Trace
open Finset Ordered
open scoped Classical

variable {X Y : Type}

open Module

/-- A public family of sets satisfying P, jointly covering A. The sets
need not be disjoint or contained in A. -/
def Cover (A : Finset X) (k : ℕ) (P : Finset X → Prop) : Prop :=
  ∃ D : Finset (Finset X), D.card ≤ k ∧ (∀ R ∈ D, P R) ∧ ∀ x ∈ A, ∃ R ∈ D, x ∈ R

variable {S A : Finset X} {T : Finset Y} {f : X → Y → ℝ} {V : Submodule ℝ (X → ℝ)}
  {P : Finset X → Prop} {k n m : ℕ}

/-- Subspace of functions vanishing on A. Its dimension measures how
many independent witnesses have been removed from consideration. -/
def vanish (V : Submodule ℝ (X → ℝ)) (A : Finset X) : Submodule ℝ V where
  carrier := {v | ∀ x ∈ A, v.val x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv x hx
    exact (congrArg₂ (· + ·) (hu x hx) (hv x hx)).trans (zero_add _)
  smul_mem' := by
    intro c v hv x hx
    exact (congrArg (c * ·) (hv x hx)).trans (mul_zero _)

theorem progress [Fintype X] {v : X → ℝ} (hv : v ∈ V) (h : ∃ x ∈ A, v x ≠ 0) :
    finrank ℝ (vanish V A) < finrank ℝ (vanish V (A.filter fun z => v z = 0)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_iff_le_not_ge.mpr ⟨fun _ hu x hx => hu x (mem_filter.mp hx).1,?_⟩
  intro he
  have hc : (⟨v,hv⟩ : V) ∈ vanish V (A.filter fun z => v z = 0) :=
    fun _ hx => (mem_filter.mp hx).2
  obtain ⟨x,hx,hn⟩ := h
  exact hn (he hc x hx)

/-- If all columns have a high certifying trace, the induced column
sets have small rank on the **original** rows of the stage. -/
theorem column_cover {D : Finset (Finset X)} (hc : D.card ≤ 2^n)
    (hs : ∀ R ∈ D, R ⊆ S)
    (hr : drk f S T < 2*k)
    (hh : ∀ y ∈ T, ∃ R ∈ D, k ≤ drk f R T ∧ ∃ c : ℝ, ∀ x ∈ R, f x y = c) :
    Cover T (2^n) (fun W => W ⊆ T ∧ drk f S W < k) := by
  let W (R : Finset X) := T.filter fun y => ∃ c : ℝ, ∀ x ∈ R, f x y = c
  refine ⟨(D.filter fun R => k ≤ drk f R T).image W,
    card_image_le.trans ((card_filter_le ..).trans hc),?_,?_⟩
  · intro B hB
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hB
    obtain ⟨hR,hk⟩ := mem_filter.mp hR
    have hw : W R ⊆ T := filter_subset _ _
    have hp := strip (f := f) (hs R hR) hw (fun _ h => (mem_filter.mp h).2)
    exact ⟨hw,by omega⟩
  intro y hy
  obtain ⟨R,hR,hk,he⟩ := hh y hy
  exact ⟨W R,mem_image_of_mem _ (mem_filter.mpr ⟨hR,hk⟩),mem_filter.mpr ⟨hy,he⟩⟩

/-- A witness supported on small traces extends a cover of its zero set. -/
theorem row_cover {D : Finset (Finset X)} {v : X → ℝ}
    (hc : D.card ≤ 2^n)
    (hv : ∀ x ∈ A, v x ≠ 0 → ∃ R ∈ D, x ∈ R ∧ P R)
    (h : Cover (A.filter fun z => v z = 0) (m*2^n) P) :
    Cover A ((m+1)*2^n) P := by
  obtain ⟨L,hl,hL,he⟩ := h
  refine ⟨L ∪ D.filter P,?_,?_,?_⟩
  · rw [Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add hl ((card_filter_le ..).trans hc))
  · intro R hR
    rcases mem_union.mp hR with hR|hR
    · exact hL R hR
    exact (mem_filter.mp hR).2
  intro x hx
  by_cases h : v x = 0
  · obtain ⟨R,hR,hr⟩ := he x (mem_filter.mpr ⟨hx,h⟩)
    exact ⟨R,mem_union_left _ hR,hr⟩
  obtain ⟨R,hR,hr,hp⟩ := hv x hx h
  exact ⟨R,mem_union_right _ (mem_filter.mpr ⟨hR,hp⟩),hr⟩

/-- At each public stage either all rows can be covered by small row
strips, or all columns by small column strips. One speaker suffices. -/
theorem stage [Fintype X]
    (hd : ∀ B ⊆ S, B.Nonempty → Dictionary f B T V n) (hr : drk f S T < 2*k)
    (m : ℕ) (ha : A ⊆ S) (hm : finrank ℝ V ≤ finrank ℝ (vanish V A) + m) :
    Cover A (m*2^n) (fun R => R ⊆ S ∧ drk f R T < k) ∨
    Cover T (2^n) (fun W => W ⊆ T ∧ drk f S W < k) := by
  induction m using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    by_cases hn : A.Nonempty
    swap
    · exact Or.inl ⟨∅,Nat.zero_le _,by simp,fun x hx => (hn ⟨x,hx⟩).elim⟩
    obtain ⟨D,hc,hs,hv⟩ := hd A ha hn
    have hs' (R) (hR : R ∈ D) := (hs R hR).trans ha
    by_cases hh : ∀ y ∈ T, ∃ R ∈ D, k ≤ drk f R T ∧ ∃ c : ℝ, ∀ x ∈ R, f x y = c
    · exact Or.inr (column_cover hc hs' hr hh)
    obtain ⟨y,hy⟩ := not_forall.mp hh
    obtain ⟨hy,hh⟩ := not_imp.mp hy
    obtain ⟨v,hv',h₀,he⟩ := hv y hy
    have hp := progress hv' h₀
    have hbound := (vanish V (A.filter fun z => v z = 0)).finrank_le
    have hm' : 0 < m := by omega
    cases m with
    | zero => omega
    | succ m =>
      have hh' : finrank ℝ V ≤ finrank ℝ (vanish V (A.filter fun z => v z = 0)) + m := by omega
      rcases ih m (Nat.lt_succ_self _) ((filter_subset _ _).trans ha) hh' with h|h
      · refine Or.inl (row_cover hc ?_ h)
        intro x hx hx'
        obtain ⟨R,hR,hr',he'⟩ := he x hx hx'
        exact ⟨R,hR,hr',hs' R hR,lt_of_not_ge (fun hk => hh ⟨R,hR,hk,he'⟩)⟩
      exact Or.inr h

#print axioms stage

end LogRank.Trace
