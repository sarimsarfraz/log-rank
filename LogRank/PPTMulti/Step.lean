module
public import LogRank.PPTMulti.Reflect
public import LogRank.PPTMulti.Fraction

/-! Grow every group simultaneously, from arbitrary admissible starting lengths. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Multi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample Mirror

variable {X A : Type} {B S R U V : X → Type}

variable [Fintype X] [DecidableEq X] [Fintype A] [∀ j, Fintype (B j)]
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
  [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

variable {G : State (System A (Flagged B) S)} [∀ j, Nonempty (R j)]

omit [Fintype X] [DecidableEq X] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] in
lemma nonempty_of_picks (e : Picks R S) : ∀ j, Nonempty (S j) :=
  fun j => (inferInstance : Nonempty (R j)).map (e j)

omit [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] in
lemma spaces (G : State (System A (Flagged B) S)) (e : Picks R S) :
    Nonempty A ∧ ∀ j, Nonempty (B j) := by
  obtain ⟨x⟩ := G.nonempty
  exact ⟨⟨x.1⟩,fun j => (nonempty_of_picks e j).map fun s => (x.2 j s).1⟩

omit [Fintype X] [DecidableEq X] in
lemma twice (S : X → Type) [∀ j, Fintype (S j)] (j : X) :
    Fintype.card (Twins S j) = 2*Fintype.card (S j) := by
  simp only [Twins,Fintype.card_sum,two_mul]

theorem step (hs : Symmetric G) (e : Picks R S) :
    ∃ (U : X → Type) (_ : ∀ j, Fintype (U j)) (_ : ∀ j, DecidableEq (U j))
      (Q : State (System A (Flagged B) U)) (f : Picks R U),
      (∀ j, 3 * Fintype.card (S j) ≤ 2 * Fintype.card (U j)) ∧ Symmetric Q ∧
      Close (output G e) (output Q f) (23/4 * √(budget A B R * fraction R S)) := by
  obtain ⟨ha,hb⟩ := spaces G e
  have := nonempty_of_picks e
  rcases le_total (budget A B R * fraction R S) (1/8) with h|h
  · have hh := budget_nn A B R
    obtain ⟨n,g,a,D,hl,hc,he⟩ := Counts.select_lengths hs
      (fun _ => Fintype.card_pos) (room h) hh
    have : ∀ j, Nonempty (Counts.slots n j) := nonempty_of_picks a
    have hsize (j : X) : 3 * Fintype.card (S j) ≤ 4 * Fintype.card (Counts.slots n j) := by
      simp only [Counts.slots,Fintype.card_fin]
      exact hl j
    obtain ⟨P,hP⟩ := reflection (marginal G g)
    refine ⟨Twins (Counts.slots n),inferInstance,inferInstance,_,tag a (blank R),fun j => ?_,
      Sites.symmetric (Twin.double P),?_⟩
    · rw [twice]
      have := hsize j
      omega
    have hbound := fine (hs.marginal g) hP a D hc
    rw [output_restrict hs e] at hbound
    exact hbound.mono ((add_le_add he (collision R hsize)).trans
      (short_cost (mul_nonneg hh (fraction_nn R S)) h))
  · obtain ⟨P,hP⟩ := reflection G
    refine ⟨Twins S,inferInstance,inferInstance,_,_,fun j => ?_,Sites.symmetric _,
      (rough hs hP e).mono (trivial_cost h)⟩
    rw [twice]
    omega

end LogRank.PPT.Multi
