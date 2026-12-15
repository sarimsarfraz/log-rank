module
public import LogRank.AltChart.Batch

/-! In a disjoint stage each marked point incurs at most one query. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

def slots (L : List (Finset α)) := L.toFinset.biUnion id

omit [Fintype α] in
lemma mem_slots {L : List (Finset α)} {x : α} : x ∈ slots L ↔ ∃ b ∈ L, x ∈ b := by
  simp [slots]

omit [Fintype α] in
lemma slots_cons (b : Finset α) (L : List (Finset α)) : slots (b::L) = b ∪ slots L := by
  simp [slots]

omit [Fintype α] in
lemma slots_disjoint {b : Finset α} {L : List (Finset α)}
    (h : ∀ c ∈ L, Disjoint b c) : Disjoint b (slots L) := by
  apply Finset.disjoint_left.mpr
  intro x hx h'
  obtain ⟨c,hc,hx'⟩ := mem_slots.mp h'
  exact disjoint_left.mp (h c hc) hx hx'

lemma slots_invariant {i : I} {g : Alt I α} {b : Finset α}
    {L : List (Finset α)} (h : ∀ c ∈ L, Disjoint b c) (hg : g ∈ batch i L) (S : Marks I α) :
    move g S i ∩ b = S i ∩ b := by
  ext x
  simp only [mem_inter,move]
  apply and_congr_left
  intro hx
  have h₁ : (g i) • x = x := batch_avoids hg (fun c hc => disjoint_left.mp (h c hc) hx)
  have h₂ : (g i)⁻¹ • x = x := inv_smul_eq_iff.mpr h₁.symm
  rw [← inv_smul_mem_iff,h₂]

variable [Finite T] {p : T →* Alt I α}

lemma stage (hp : Function.Surjective p) (i : I) (L : List (Finset α))
    (hd : L.Pairwise Disjoint) (hb : ∀ b ∈ L, 5 ≤ b.card ∧ b.card ≤ 8) :
    Covers p (batch i L) (fun S => (S i ∩ slots L).card) := by
  induction L with
  | nil => rw [batch_nil]; exact Covers.one _ _
  | cons b L ih =>
    obtain ⟨h,hL⟩ := List.pairwise_cons.mp hd
    obtain ⟨h₁,h₂⟩ := hb b List.mem_cons_self
    rw [batch_cons]
    refine (switch hp i b h₁ h₂).mul (ih hL (fun c hc => hb c (List.mem_cons_of_mem _ hc)))
      (fun S g hg => congrArg card (slots_invariant h hg S)) ?_
    intro S
    rw [slots_cons,inter_union_distrib_left,card_union_of_disjoint
      ((slots_disjoint h).mono inter_subset_right inter_subset_right),add_comm]

end LogRank.AltChart
