module

public import LogRank.Trace.Eliminate

/-!
# Decision lists on a common predicate dictionary
-/

@[expose] public section
noncomputable section
namespace LogRank.Trace
open Finset Ordered
open scoped Classical

variable {X Y : Type}

open Module

variable {A S : Finset X} {T : Finset Y} {f : X → Y → ℝ} {D : Finset (Finset X)}
  {d n : ℕ}

def indicator (R : Finset X) (x : X) : ℝ := if x ∈ R then 1 else 0

def traceSpace (D : Finset (Finset X)) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range fun R : D => indicator R.val)

theorem traceSpace_dim (D : Finset (Finset X)) : finrank ℝ (traceSpace D) ≤ D.card :=
  (finrank_range_le_card (R := ℝ) (fun R : D => indicator R.val)).trans_eq (Fintype.card_coe D)

/-- It suffices to find one nonempty certifying trace per column.
Its own indicator is the required witness. -/
theorem one_dictionary (hc : D.card ≤ 2^n)
    (hh : ∀ y ∈ T, ∃ R ∈ D, (A ∩ R).Nonempty ∧ ∃ c : ℝ, ∀ x ∈ A ∩ R, f x y = c) :
    Dictionary f A T (traceSpace D) n := by
  refine ⟨D.image (A ∩ ·), card_image_le.trans hc, ?_, ?_⟩
  · intro U hU
    obtain ⟨R,_,rfl⟩ := mem_image.mp hU
    exact inter_subset_left
  intro y hy
  obtain ⟨R,hR,⟨x,hx⟩,he⟩ := hh y hy
  obtain ⟨ha,hr⟩ := mem_inter.mp hx
  refine ⟨indicator R,Submodule.subset_span ⟨⟨R,hR⟩,rfl⟩,⟨x,ha,by simp [indicator,hr]⟩,?_⟩
  intro z hz h
  have hR' : z ∈ R := by
    by_contra hn
    exact h (ite_eq_right hn)
  exact ⟨A ∩ R,mem_image_of_mem _ hR,mem_inter.mpr ⟨hz,hR'⟩,he⟩

theorem one_trace [Fintype X] [Fintype Y] (hr : (Matrix.of f).rank ≤ 2^d)
    (hc : D.card ≤ 2^n)
    (hh : ∀ A ⊆ S, A.Nonempty → ∀ y ∈ T, ∃ R ∈ D,
      (A ∩ R).Nonempty ∧ ∃ c : ℝ, ∀ x ∈ A ∩ R, f x y = c) :
    BobOn f S T ((d+1)*(n+n)) := by
  exact explicit hr ((traceSpace_dim D).trans hc) fun A ha hn => one_dictionary hc (hh A ha hn)

/-- The first predicate with a nonempty trace works. If none is left,
the default certifies the whole current row set. -/
theorem first [Fintype X] (b : ℝ) (L : List (Finset X × ℝ)) (hA : A.Nonempty)
    (hL : ∀ p ∈ L, p.1 ∈ D) :
    ∃ R ∈ insert univ D, (A ∩ R).Nonempty ∧ ∃ c : ℝ, ∀ x ∈ A ∩ R, run b x L = c := by
  induction L with
  | nil => exact ⟨univ,mem_insert_self ..,by simpa using hA,b,fun _ _ => rfl⟩
  | cons p L ih =>
    obtain ⟨R,c⟩ := p
    by_cases hh : (A ∩ R).Nonempty
    · refine ⟨R,mem_insert_of_mem (hL _ List.mem_cons_self),hh,c,?_⟩
      intro x hx
      rw [run,ite_eq_left (mem_inter.mp hx).2]
    obtain ⟨U,hU,hu,r,he⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    refine ⟨U,hU,hu,r,?_⟩
    intro x hx
    have hn : x ∉ R := fun h => hh ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,h⟩⟩
    rw [run,ite_eq_right hn,he x hx]

theorem decision_lists : DecisionLists := by
  intro X Y _ _ f S T d n D hd hr hc hy
  have hc' : (insert univ D).card ≤ 2^(n+1) := by
    apply (card_insert_le ..).trans
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^n := by positivity
    omega
  refine (one_trace hr hc' ?_).mono (Nat.mul_le_mul (by omega) (by omega))
  intro A ha hn y h
  obtain ⟨b,L,hL,he⟩ := hy y h
  obtain ⟨R,hR,hA,c,hc⟩ := first b L hn hL
  exact ⟨R,hR,hA,c,fun x hx => (he x (ha (mem_inter.mp hx).1)).trans (hc x hx)⟩

#print axioms one_trace
#print axioms decision_lists

end LogRank.Trace
