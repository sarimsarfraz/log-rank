module
public import LogRank.Matching.Colors
public import LogRank.MatchingCubicBase.Spec

/-! Degree-three defects at ordinary vertices and incompatibility at the two new vertices. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

namespace Contract

variable [Fintype E] {G : Network V E} {S T : Finset V} {x y : E → ℝ} {M : Finset E}
variable [Fintype V] {N : Finset (Edge G S)} {P : Finset (Edge G T)}

lemma good_inside (hc : Cubic G) (hs : Tight G S) (v : ↥S)
    (h : GoodAt (net G S) (some v)) : GoodAt G v.val := by
  obtain ⟨N,hN⟩ := h
  have hv : (boundary N).card = 1 := by rw [boundary_card,hN]; simp
  obtain ⟨e,he⟩ := card_eq_one.mp hv
  have he' : e ∈ cut G S := (mem_inter.mp (show e ∈ boundary N by rw [he]; simp)).2
  obtain ⟨P,hP,hb⟩ := fill hc hs.compl (show e ∈ cut G Sᶜ by rwa [cut_compl])
  obtain ⟨M,hM,hM'⟩ := glue rfl (he.trans hb.symm)
  refine ⟨M,fun w => ?_⟩
  by_cases hw : w ∈ S
  · rw [← degree_part G S M ⟨w,hw⟩,hM,hN]
    simp [Subtype.ext_iff]
  have hn : w ≠ v.val := fun h => hw (h.symm ▸ v.property)
  rw [ite_eq_right hn]
  exact inside hM' (fun _ => hP _) w (mem_compl.mpr hw)

lemma good_port (hc : Cubic G) (hs : Tight G S) (h : GoodAt (net G S) none) :
    ∃ N : Finset (Edge G S), boundary N = cut G S ∧
      ∀ v : ↥S, (N ∩ incident (net G S) (some v)).card = 1 := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,eq_of_subset_of_card_le inter_subset_right ?_,fun v => ?_⟩
  · rw [three hc hs,boundary_card,hN]
    simp
  rw [hN]
  simp

lemma mem_bad {v : V} : v ∈ bad G ↔ ¬GoodAt G v := by simp [bad]

lemma one_bad (hc : Cubic G) (hs : Tight G S) :
    none ∈ bad (net G S) ∨ none ∈ bad (net G Sᶜ) := by
  rw [mem_bad,mem_bad]
  by_contra! h
  obtain ⟨N,hN,hN'⟩ := good_port hc hs h.1
  obtain ⟨P,hP,hP'⟩ := good_port hc hs.compl h.2
  obtain ⟨M,hM,hM'⟩ := glue (S := S) (T := Sᶜ) (N := N) (P := P) rfl
    (by rw [hN,hP,cut_compl])
  have he := hs M (perfect rfl hM hM' hN' hP')
  rw [boundary_eq hM,hN,three hc hs] at he
  contradiction

lemma bad_inside (hc : Cubic G) (hs : Tight G S) :
    (bad G ∩ S).card ≤ ((bad (net G S)).erase none).card := by
  apply card_le_card_of_injOn (proj S)
  · intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    have he : proj S v = some ⟨v,h₂⟩ := proj_some.mpr rfl
    rw [he]
    exact mem_erase.mpr ⟨by simp,mem_bad.mpr (fun hh =>
      mem_bad.mp h₁ (good_inside hc hs ⟨_,h₂⟩ hh))⟩
  exact fun _ hv _ _ => proj_inj (mem_inter.mp hv).2

theorem bad_split (hc : Cubic G) (hs : Tight G S) :
    (bad G).card + 1 ≤ (bad (net G S)).card + (bad (net G Sᶜ)).card := by
  have h₁ := bad_inside hc hs
  have h₂ := bad_inside hc hs.compl
  have he : bad G ∩ Sᶜ = bad G \ S := by ext; simp
  rw [he] at h₂
  have := card_sdiff_add_card_inter (bad G) S
  rcases one_bad hc hs with ha|ha
  · have := card_erase_add_one ha
    have := h₂.trans card_erase_le
    omega
  have := card_erase_add_one ha
  have := h₁.trans card_erase_le
  omega

end Contract

end LogRank.Matching
