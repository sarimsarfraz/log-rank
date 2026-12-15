module

public import LogRank.GroupTests.Sequence
public import LogRank.GroupClosure.Partition

/-!
# Fixing representatives and a common subgroup before testing

First maximize the family by event refinement alone. Then choose one
representative of each edge, intersect their witnessing subgroups and
enforce full image there. Subsequent swaps can use smaller subgroups
to identify their parts without changing the probes or the subgroup
used to compute any of the phases.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.GroupTests

open GroupClosure

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
  {E F : Event X I} {H : Region X} {w g : Finset I → Label X I}
  {V S : Finset (Finset I)} {e : Finset I}

def available (E : Event X I) (V : Finset (Finset I)) (w : Finset I → Label X I)
    (k : ℕ) : Finset (Finset I) :=
  univ.filter fun e => e.card = k ∧ ∃ a, Piece E V w e a

@[simp] lemma mem_available :
    e ∈ available E V w k ↔ e.card = k ∧ ∃ a, Piece E V w e a :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma available_mono (hf : Refines F E) : available E V w k ⊆ available F V w k := by
  intro e he
  obtain ⟨h, a, ha⟩ := mem_available.mp he
  exact mem_available.mpr ⟨h, a, ha.shrink hf⟩

lemma saturate (he : Large E) (V : Finset (Finset I)) (w : Finset I → Label X I) (k : ℕ) :
    ∃ F, Large F ∧ Refines F E ∧
      ∀ M, Large M → Refines M F → available M V w k = available F V w k := by
  let T : Finset (Finset (Finset I)) :=
    univ.filter fun S => ∃ F, Large F ∧ Refines F E ∧ available F V w k = S
  have ht (F) (hF : Large F) (hf : Refines F E) : available F V w k ∈ T :=
    mem_filter.mpr ⟨mem_univ _, F, hF, hf, rfl⟩
  obtain ⟨S, hS, hmax⟩ := T.exists_max_image card ⟨_, ht E he (.refl E)⟩
  obtain ⟨F, hF, hf, rfl⟩ := (mem_filter.mp hS).2
  exact ⟨F, hF, hf, fun M hM hm =>
    (eq_of_subset_of_card_le (available_mono hm) (hmax _ (ht M hM (hm.trans hf)))).symm⟩

lemma common (hg : ∀ e ∈ S, Piece E V w e (g e)) :
    ∃ H : Region X, Admissible H ∧ ∀ e ∈ S, Equation E H (g e) (parts V e) w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤, Admissible.top _, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨H, hH, hh⟩ := ih (fun f hf => hg f (mem_insert_of_mem hf))
    obtain ⟨K, hK, hk⟩ := (hg e (mem_insert_self _ _)).stored
    refine ⟨H ⊓ K, hH.inf hK, ?_⟩
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact hk.restrict inf_le_right
    exact (hh f hf).restrict inf_le_left

lemma place_all (he : Large E) (hH : Admissible H)
    (hg : ∀ e ∈ S, Piece E V w e (g e))
    (hq : ∀ e ∈ S, Equation E H (g e) (parts V e) w) :
    ∃ F, Large F ∧ Refines F E ∧ ∀ e ∈ S, Placed F H w (parts V e) (g e) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨E, he, .refl _, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨F, hF, hf, hr⟩ := ih (fun f h => hg f (mem_insert_of_mem h))
      (fun f h => hq f (mem_insert_of_mem h))
    obtain ⟨L, hL, hl, hl'⟩ := place ((hg e (mem_insert_self _ _)).valid.shrink hf)
      hF hH ((hq e (mem_insert_self _ _)).shrink hf)
    refine ⟨L, hL, hl.trans hf, ?_⟩
    intro f h
    rcases mem_insert.mp h with rfl | h
    · exact hl'
    exact (hr f h).shrink hl

/-- All the hypotheses to be preserved through a finite sequence of
positive refinements, with a fixed family, labels, and test subgroup. -/
structure Stored (E : Event X I) (H : Region X) (k : ℕ) (V S : Finset (Finset I))
    (w g : Finset I → Label X I) : Prop where
  blocks : Blocks E V w
  indivisible : Indivisible E V w
  admissible : Admissible H
  sizes : ∀ e ∈ S, e.card = k
  pieces : ∀ e ∈ S, Piece E V w e (g e)
  placed : ∀ e ∈ S, Placed E H w (parts V e) (g e)
  closed : ∀ F, Large F → Refines F E → available F V w k ⊆ S

lemma Stored.shrink (hs : Stored E H k V S w g) (hf : Refines F E) : Stored F H k V S w g :=
  ⟨hs.blocks.shrink hf, hs.indivisible.shrink hf, hs.admissible, hs.sizes,
    fun e h => (hs.pieces e h).shrink hf, fun e h => (hs.placed e h).shrink hf,
    fun M hM hm => hs.closed M hM (hm.trans hf)⟩

theorem prepare (he : Large E) (hv : Blocks E V w) (hi : Indivisible E V w)
    (k : ℕ) (D : Source X) :
    ∃ F H S g, Large F ∧ available E V w k ⊆ S ∧ Stored F H k V S w g ∧
      Rich F (live D H V S w g) := by
  obtain ⟨R, hR, hr, hs⟩ := saturate he V w k
  let S := available R V w k
  have hg (e : Finset I) : ∃ a, e ∈ S → Piece R V w e a := by
    by_cases h : e ∈ S
    · obtain ⟨a, ha⟩ := (mem_available.mp h).2
      exact ⟨a, fun _ => ha⟩
    exact ⟨fun i _ => (X.P i).triv, fun h' => (h h').elim⟩
  choose g hg using hg
  obtain ⟨H, hH, hq⟩ := common hg
  obtain ⟨M, hM, hm, hplaced⟩ := place_all hR hH hg hq
  obtain ⟨F, hF, hf, hp⟩ := hM.positive
  have hs' : Stored F H k V S w g :=
    ⟨hv.shrink ((hf.trans hm).trans hr), hi.shrink ((hf.trans hm).trans hr), hH,
      fun e h => (mem_available.mp h).1, fun e h => (hg e h).shrink (hf.trans hm),
      fun e h => (hplaced e h).shrink hf,
      fun L hL hl => (hs L hL ((hl.trans hf).trans hm)).subset⟩
  exact ⟨F, H, S, g, hF, available_mono hr, hs',
    initial_rich D hs'.placed (fun e h => (hs'.pieces e h).valid.supported hp)⟩

end LogRank.GroupTests
