module
public import LogRank.Sections.Cosets
public import LogRank.AltProjective.Basic

/-! A large alternating subgroup from two coset packings. -/
@[expose] public section
noncomputable section
namespace LogRank.AltIndex
open AltProjective Sections Equiv Finset Subgroup Real
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

variable (H : Subgroup (alternatingGroup α))

/-- Maximize the number of pairwise commuting five-point groups absent from H.
Their supports meet every other absent five-point group. -/
theorem pack :
    ∃ S : Finset α, (S.card:ℝ) ≤ 20 * log H.index ∧
      ∀ t ⊆ Sᶜ, t.card = 5 → AA t ≤ H := by
  let Bad (L : Subgroup (alternatingGroup α)) := ¬L ≤ H ∧ ∃ t : Finset α, t.card = 5 ∧ AA t = L
  let F : Finset (Finset (Subgroup (alternatingGroup α))) :=
    univ.filter fun s => Commutes s ∧ ∀ L ∈ s, Bad L
  have hm (s) : s ∈ F ↔ Commutes s ∧ ∀ L ∈ s, Bad L := by simp only [F,mem_filter,mem_univ,true_and]
  obtain ⟨s,hs,hmax⟩ := F.exists_max_image card ⟨∅,(hm _).mpr
    ⟨fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨hc,hb⟩ := (hm s).mp hs
  have hcost : (s.card:ℝ) ≤ 4 * log H.index := by
    apply coset_bound hc
    intro L hl
    obtain ⟨hn,t,ht,rfl⟩ := hb L hl
    rwa [AA_perfect ht.ge]
  choose B hB hL using fun l : s => (hb _ l.property).2
  let S := s.attach.biUnion B
  refine ⟨S,?_,?_⟩
  · have hsize := card_biUnion_le_card_mul s.attach B 5 (fun l _ => (hB l).le)
    rw [card_attach] at hsize
    refine (Nat.cast_le.mpr hsize).trans ?_
    push_cast
    linarith only [hcost]
  intro t ht h5
  by_contra hn
  have ht' (L) (h : L ∈ s) : AA t ≤ centralizer (L : Set (alternatingGroup α)) := by
    rw [← show AA (B ⟨L,h⟩) = L from hL ⟨L,h⟩]
    apply AA_disjoint
    exact Finset.disjoint_left.mpr fun x hx hx' => (mem_compl.mp (ht hx))
      (mem_biUnion.mpr ⟨⟨L,h⟩,mem_attach _ _,hx'⟩)
  have hne : AA t ∉ s := by
    intro h
    have he := commutator_eq_bot_iff_le_centralizer.mpr (ht' _ h)
    rw [AA_perfect h5.ge] at he
    exact hn (he.le.trans bot_le)
  have hle := hmax (insert (AA t) s) ((hm _).mpr (by
    constructor
    · intro L hl K hk h
      rcases mem_insert.mp hl with rfl|hl <;> rcases mem_insert.mp hk with rfl|hk
      · exact False.elim (h rfl)
      · exact ht' _ hk
      · exact le_centralizer_iff.mpr (ht' _ hl)
      · exact hc L hl K hk h
    intro L hl
    rcases mem_insert.mp hl with rfl|hl
    · exact ⟨hn,t,h5,rfl⟩
    exact hb L hl))
  rw [card_insert_of_notMem hne] at hle
  omega

end LogRank.AltIndex
