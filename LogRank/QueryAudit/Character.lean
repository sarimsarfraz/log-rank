module
public import LogRank.QueryAudit.Tree
public import LogRank.QueryAudit.Orders

/-! Finite-branching trees querying exact complex character values. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

abbrev CharTree (G : Type) [AddCommGroup G] [Fintype G] :=
  Tree (AddChar G ℂ) (fun q => ↥(answers q))

def observe (q : AddChar G ℂ) (x : G) : ↥(answers q) :=
  ⟨q x,mem_answers q x⟩

def price (q : AddChar G ℂ) : ℕ := Nat.clog 2 (answers q).card

lemma branch (q : AddChar G ℂ) (F : ↥(answers q) → G → Bool) (k : ℕ)
    (h : ∀ z, CharacterTree (F z) k) :
    CharacterTree (fun x => F (observe q x) x) (k + price q) := by
  let F' (z : ℂ) : G → Bool := if hz : z ∈ answers q then F ⟨z,hz⟩ else fun _ => false
  have hc (z : ℂ) : CharacterTree (F' z) k := by
    dsimp [F']
    split
    · exact h _
    · exact .leaf false k
  simpa only [F',observe,dite_eq_left (mem_answers q _),price,count_eq] using
    CharacterTree.ask q F' k hc

/-- The full image size, irrespective of the prefix, determines the price.
Only reached paths contribute to the worst-case cost. -/
theorem character_iff (f : G → Bool) (k : ℕ) :
    CharacterTree f k ↔ ∃ t : CharTree G, t.run observe = f ∧
      ∀ x, t.bits observe price x ≤ k := by
  constructor
  · intro h
    induction h with
    | leaf b n => exact ⟨.leaf b,rfl,fun _ => Nat.zero_le _⟩
    | ask q F n _ ih =>
      choose t he hc using ih
      refine ⟨.ask q (fun a => t a.val),?_,?_⟩
      · funext x
        rw [Tree.run,he]
        rfl
      · intro x
        rw [Tree.bits,price,count_eq]
        exact Nat.add_le_add_right (hc _ x) _
  · rintro ⟨t,rfl,h⟩
    exact Tree.sound observe price CharacterTree CharacterTree.leaf branch t k h

end LogRank.QueryAudit
