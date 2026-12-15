module
public import LogRank.MixedSampling.Switch

/-!
# Simultaneous success and isolation

Count all tuples, averaging over replacement of a single entry.
The first failure during construction of a tuple and failures of
isolation in a successful tuple are both local events of low density.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd.Private
open Finset MixedSampling Function
open scoped Classical

variable {B J : Type} [Fintype B] [Nonempty B] [Fintype J] [DecidableEq J] {C : ℕ}

def event (P : (J → B) → Prop) := univ.filter P

omit [Nonempty B] in
lemma mem_event {P : (J → B) → Prop} {x : J → B} : x ∈ event P ↔ P x := by
  simp [event]

def rare (C : ℕ) (j : J) (P : (J → B) → Prop) :=
  ∀ x : J → B, C * (univ.filter fun b => P (update x j b)).card ≤ 2 * Fintype.card B

lemma count_rare {P : (J → B) → Prop} {j : J} (h : rare C j P) :
    C * (event P).card ≤ 2 * Fintype.card (J → B) := by
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := B))
  rw [event,card_filter,mul_left_comm,average j,sum_comm,mul_sum]
  calc
    _ ≤ ∑ _ : J → B, 2 * Fintype.card B := by
      refine sum_le_sum fun x _ => ?_
      simpa only [card_filter] using h x
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; ring

theorem simultaneous (Good : Finset J → (J → B) → Prop) (Goal : J → (J → B) → Prop)
    (hc : 4 * Fintype.card J < C)
    (h0 : ∀ x, Good ∅ x)
    (h1 : ∀ E, ∀ j ∉ E, rare C j (fun x => Good E x ∧ ¬Good (insert j E) x))
    (h2 : ∀ j, rare C j (fun x => Good univ x ∧ ¬Goal j x)) :
    ∃ x, Good univ x ∧ ∀ j, Goal j x := by
  let N := Fintype.card (J → B)
  let F (E : Finset J) := univ.filter fun x => ¬Good E x
  have hF (E : Finset J) : C * (F E).card ≤ E.card * (2*N) := by
    induction E using Finset.induction_on with
    | empty => simp [F,h0]
    | @insert j E hj ih =>
      let R := event fun x => Good E x ∧ ¬Good (insert j E) x
      have hR : C * R.card ≤ 2*N := count_rare (h1 E j hj)
      have hsub : F (insert j E) ⊆ F E ∪ R := by
        intro x hx
        have hn := (mem_filter.mp hx).2
        by_cases hg : Good E x
        · exact mem_union_right _ (mem_event.mpr ⟨hg,hn⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
      rw [card_insert_of_notMem hj,Nat.succ_mul]
      refine (Nat.mul_le_mul_left C ((card_le_card hsub).trans (card_union_le ..))).trans ?_
      rw [Nat.mul_add]
      exact Nat.add_le_add ih hR
  let D (j : J) := event fun x => Good univ x ∧ ¬Goal j x
  have hD : C * (univ.biUnion D).card ≤ Fintype.card J * (2*N) := by
    refine (Nat.mul_le_mul_left C card_biUnion_le).trans ?_
    rw [mul_sum,← card_univ,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ => count_rare (h2 j)
  by_contra hs
  have hall : univ ⊆ F univ ∪ univ.biUnion D := by
    intro x _
    by_cases hg : Good univ x
    · have hn : ¬∀ j, Goal j x := fun h => hs ⟨x,hg,h⟩
      obtain ⟨j,hj⟩ := not_forall.mp hn
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_univ _,mem_event.mpr ⟨hg,hj⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have hh := Nat.mul_le_mul_left C ((card_le_card hall).trans (card_union_le ..))
  rw [card_univ,Nat.mul_add] at hh
  have hm := hF univ
  rw [card_univ] at hm
  apply (Nat.mul_lt_mul_of_pos_right hc (Fintype.card_pos (α := J → B))).not_ge
  exact hh.trans ((Nat.add_le_add hm hD).trans_eq (by unfold N; ring))

end LogRank.MixedAnd.Private
