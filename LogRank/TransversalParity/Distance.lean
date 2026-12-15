module

public import LogRank.TransversalParity.Budget
public import LogRank.TransversalParity.Partial

/-!
# Distance of a top parity pattern from the full transversal family
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Triple

variable {d : ℕ} {E F : Finset (Finset X)}

lemma parity_cover (d : ℕ) (E F : Finset (Finset X))
    (he : ∀ U ∈ E, U.card = d) (hf : ∀ U ∈ F, U.card = d) :
    ∃ C : Finset (Finset X), C.card ≤ ((E \ F) ∪ (F \ E)).card * (2^d-1) ∧
      ∀ V : Finset X, V.Nonempty → V ∉ C → extensions E V = extensions F V := by
  let J := (E \ F) ∪ (F \ E)
  let C := J.biUnion fun U => U.powerset.erase ∅
  refine ⟨C,?_,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ = ∑ _ ∈ J, (2^d-1) := by
        refine sum_congr rfl fun U hU => ?_
        have hu : U.card = d := by
          rcases mem_union.mp hU with h|h
          · exact he _ (mem_sdiff.mp h).1
          exact hf _ (mem_sdiff.mp h).1
        rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,hu]
      _ = J.card * (2^d-1) := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := le_rfl
  intro V hn hc
  have hV (U : Finset X) (hu : V ⊆ U) : U ∉ J := by
    intro hj
    exact hc (mem_biUnion.mpr ⟨U,hj,mem_erase.mpr ⟨hn.ne_empty,mem_powerset.mpr hu⟩⟩)
  apply congrArg Finset.card
  ext U
  simp only [mem_filter]
  constructor
  · rintro ⟨he,hu⟩
    exact ⟨by_contra (fun h => hV U hu (mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩))),hu⟩
  rintro ⟨hf,hu⟩
  exact ⟨by_contra (fun h => hV U hu (mem_union_right _ (mem_sdiff.mpr ⟨hf,h⟩))),hu⟩

theorem parity_distance : ParityDistance := by
  intro I X _ _ a ha b h d F E
  have hd : 1 ≤ d := Fintype.card_pos
  obtain ⟨C,hc,hC⟩ := parity_cover d E F
    (fun _ hu => (mem_powersetCard.mp (mem_filter.mp hu).1).2)
    (by intro U hu; obtain ⟨x,_,rfl⟩ := mem_image.mp hu; exact word_card ha _)
  let H := (ground a).powerset.filter fun V => V.Nonempty ∧ Odd (extensions E V)
  have hh : H.card ≤ 4^(d-1) :=
    le_trans (Nat.le_add_right _ _) (parity_bound _ _ d hd h)
  have hs : (family a).erase ∅ ⊆ H ∪ C := by
    intro V hv
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    by_cases he : V ∈ C
    · exact mem_union_right _ he
    have hV : V.Nonempty := nonempty_iff_ne_empty.mpr hn
    have hu : V ⊆ ground a := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact selection_sub a x
    exact mem_union_left _ (mem_filter.mpr ⟨mem_powerset.mpr hu,hV,by
      rw [hC V hV he]
      exact odd_extensions ha hv⟩)
  have hk := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add hh hc))
  rw [card_erase_of_mem (family_empty a),family_card ha] at hk
  exact hk

theorem odd_obstruction : OddObstruction := by
  intro I X _ _ a ha b h he
  by_contra! hn
  let d := Fintype.card I
  have hh : oddTerms (ground a) b d = full a := by
    ext U
    constructor
    · intro hu
      obtain ⟨hc,hb⟩ := mem_filter.mp hu
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hc
      have hx : ∃ x, U = word a x := by_contra (fun hx => hb (he _ hs hc hx))
      obtain ⟨x,rfl⟩ := hx
      exact full_mem _ _
    intro hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨word_sub _ _,word_card ha x⟩,hn x⟩
  have hp : 4^d - 1 ≤ 4^(d-1) + ((full a \ full a) ∪ (full a \ full a)).card * (2^d-1) := by
    simpa only [hh,full,d] using parity_distance a ha b h
  have hd : 1 ≤ d := Fintype.card_pos
  simp at hp
  rw [show 4^d = 4^(d-1)*4 from by rw [← pow_succ,Nat.sub_add_cancel hd]] at hp
  have : 0 < 4^(d-1) := by positivity
  omega

#print axioms parity_distance
#print axioms odd_obstruction

end LogRank.Transversal
