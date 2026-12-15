module

public import LogRank.MatchingCubicBase.Interior

/-!
# The four-vertex alternative
-/

@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E : Type}

namespace CubicBase

variable [Fintype E] {G : Network V E}

variable [Fintype V]

/-- On four vertices a failed star witness forces a partition of the edge set
into two vertex stars. This includes the case of three parallel edges. -/
lemma stars (hc : Cubic G) (h4 : Fintype.card V = 4)
    (v : V) (hb : ¬ GoodAt G v) :
    ∃ w, w ≠ v ∧ Disjoint (incident G v) (incident G w) ∧
      incident G v ∪ incident G w = univ := by
  have he : Fintype.card E = 6 := by have := sizes hc; omega
  let f (w : V) := (incident G v ∩ incident G w).card
  have hsum : ∑ w, f w = 6 := by
    unfold f
    rw [incidence]
    simp [G.two,hc.1]
  have heq : f v = 3 := by simp [f,hc.1]
  have hzero : ∃ w ∈ univ.erase v, f w = 0 := by
    by_contra! hpos
    have hle : ∀ w ∈ univ.erase v, 1 ≤ f w := by
      intro w hw
      have := hpos w hw
      omega
    have ht := sum_erase_add univ f (mem_univ v)
    have hs : ∑ _w ∈ univ.erase v, (1:ℕ) = ∑ w ∈ univ.erase v, f w := by
      simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ v),card_univ]
      omega
    apply hb
    refine ⟨incident G v,fun w => ?_⟩
    split
    · subst w; exact heq
    next hw => exact ((sum_eq_sum_iff_of_le hle).mp hs w (mem_erase.mpr ⟨hw,mem_univ _⟩)).symm
  obtain ⟨w,hw,hf⟩ := hzero
  have hd : Disjoint (incident G v) (incident G w) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hf)
  exact ⟨w,(mem_erase.mp hw).1,hd,(card_eq_iff_eq_univ _).mp (by
    rw [card_union_of_disjoint hd,hc.1,hc.1,he])⟩

lemma sum_degrees (G : Network V E) (z : E → ℝ) :
    ∑ v, degrees G z v = 2 * ∑ e, z e := by
  change ∑ v, ∑ e ∈ incident G v, z e = _
  simp only [incident,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,G.two,nsmul_eq_mul]
  norm_num

/-- The two stars impose a nontrivial linear relation among the vertex sums. -/
lemma rank_lt (hc : Cubic G) (h4 : Fintype.card V = 4) (hb : (bad G).Nonempty) :
    finrank ℝ (degrees G).range < Fintype.card V := by
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,hw,hd,he⟩ := stars hc h4 v (mem_filter.mp hv).2
  have hns : ¬ Function.Surjective (degrees G) := by
    intro h
    obtain ⟨z,hz⟩ := h (fun u => if u = v then 1 else 0)
    have hs := sum_degrees G z
    rw [hz] at hs
    simp only [sum_ite_eq',mem_univ,ite_true] at hs
    have hx : ∑ e, z e = degrees G z v + degrees G z w := by
      rw [← he,sum_union hd]
      rfl
    simp [hz,hw] at hx
    linarith
  have hlt : (degrees G).range < ⊤ := lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hns)
  simpa [finrank_top,finrank_pi] using Submodule.finrank_lt_finrank_of_lt hlt

end CubicBase


end LogRank.Matching
