module
public import LogRank.Trace.Eliminate

/-! Public deletions. Each label can be removed only once. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}


open Trace

/-- Alice can name a low trace in the round in which it was deleted,
or report that her row survived. The ordered sequence of deletions is public. -/
theorem prune (D : I → Finset X) (P : Finset X → Prop) (L : Finset I) (S : Finset X) :
    ∃ A ⊆ S, (∀ i ∈ L, (A ∩ D i).Nonempty → ¬ P (A ∩ D i)) ∧
      Cover S (L.card+1) (fun R => R ⊆ S ∧ (P R ∨ R = A)) := by
  induction L using Finset.strongInductionOn generalizing S with
  | _ L ih =>
    by_cases hh : ∀ i ∈ L, (S ∩ D i).Nonempty → ¬ P (S ∩ D i)
    · refine ⟨S,Subset.rfl,hh,{S},by simp,?_,?_⟩
      · intro R hR
        obtain rfl := mem_singleton.mp hR
        exact ⟨Subset.rfl,Or.inr rfl⟩
      exact fun x hx => ⟨S,mem_singleton_self _,hx⟩
    push Not at hh
    obtain ⟨i,hi,hne,hp⟩ := hh
    let U := S \ D i
    have hu : U ⊆ S := sdiff_subset
    obtain ⟨A,ha,hh,B,hc,hb,he⟩ := ih (L.erase i) (erase_ssubset hi) U
    refine ⟨A,ha.trans hu,?_,insert (S ∩ D i) B,?_,?_,?_⟩
    · intro j hj hn
      have hji : j ≠ i := by
        rintro rfl
        obtain ⟨x,hx⟩ := hn
        exact (mem_sdiff.mp (ha (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
      exact hh j (mem_erase.mpr ⟨hji,hj⟩) hn
    · apply (card_insert_le ..).trans
      have h := card_pos.mpr (show L.Nonempty from ⟨i,hi⟩)
      rw [card_erase_of_mem hi] at hc
      omega
    · intro R hR
      rcases mem_insert.mp hR with rfl|hr
      · exact ⟨inter_subset_left,Or.inl hp⟩
      obtain ⟨h₁,h₂⟩ := hb _ hr
      exact ⟨h₁.trans hu,h₂⟩
    intro x hx
    by_cases hxi : x ∈ D i
    · exact ⟨_,mem_insert_self ..,mem_inter.mpr ⟨hx,hxi⟩⟩
    obtain ⟨R,hR,hx⟩ := he x (mem_sdiff.mpr ⟨hx,hxi⟩)
    exact ⟨R,mem_insert_of_mem hR,hx⟩

end LogRank.IteratedTrace
