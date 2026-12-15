module

public import LogRank.TransversalEnergy.Shadow
public import LogRank.TransversalEnergy.Triples

/-!
# All signs and extra degree-d monomials through seven triples
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Triple

variable [Fintype I] [Nonempty I] {a : I → Fin 3 → X} (ha : Function.Injective (Function.uncurry a))

include ha

lemma incidence : ∑ V ∈ shadow a, extensions (full a) V = 3^Fintype.card I * Fintype.card I := by
  let d := Fintype.card I
  have hd : 1 ≤ d := Fintype.card_pos
  have he (U : Finset X) (hU : U ∈ full a) :
      ((shadow a).filter fun V => V ⊆ U).card = d := by
    have heq : (shadow a).filter (fun V => V ⊆ U) = U.powersetCard (d - 1) := by
      ext V
      constructor
      · intro hv
        obtain ⟨hv,hvU⟩ := mem_filter.mp hv
        obtain ⟨_,_,hc⟩ := in_shadow hv
        exact mem_powersetCard.mpr ⟨hvU,hc⟩
      intro hv
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨U,hU,hv⟩,(mem_powersetCard.mp hv).1⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    rw [heq,card_powersetCard,word_card ha x,Nat.choose_symm hd,Nat.choose_one_right]
  unfold extensions
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _U ∈ full a, d := sum_congr rfl fun U hU => by rw [← card_filter]; exact he U hU
    _ = _ := by rw [sum_const,smul_eq_mul,full_card ha]

theorem necessary {c : Finset X → ℝ} {lo hi : ℝ}
    (hd : 2 ≤ Fintype.card I)
    (hv : ∀ Z ⊆ ground a, value c Z = lo ∨ value c Z = hi)
    (hc : ∀ U ⊆ ground a, c U ≠ 0 → U.card ≤ Fintype.card I)
    (hn : ∀ x : I → Fin 3, c (word a x) ≠ 0) :
    2 * (3^Fintype.card I * Fintype.card I) ≤
      max (Fintype.card I) 6 * 4^(Fintype.card I-1) := by
  let d := Fintype.card I
  have he : full a ⊆ maximal c (ground a) d := by
    intro U hU
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨word_sub a x,word_card ha x⟩,hn x⟩
  have hb := shadow_bound (ground a) c lo hi d (d-1) 2 (by unfold d; omega)
    (by unfold d; omega) hv hc (full a) he (shadow a) (shadow_sub a)
    (fun _ hu ht hn => two ha hu ht hn)
  rw [Nat.choose_symm (show 1 ≤ d by omega),Nat.choose_one_right] at hb
  rw [← incidence ha,mul_sum]
  refine le_trans ?_ hb
  exact sum_le_sum fun V hV => by rw [three ha hV]; norm_num

omit [Fintype I] [Nonempty I] ha in
lemma small {d : ℕ} (hd : 2 ≤ d) (h : d ≤ 7) :
    max d 6 * 4^(d-1) < 2 * (3^d * d) := by
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

end Triple

/-- All signs, arbitrary magnitudes and arbitrary extra top terms are allowed.
The one-triple endpoint is handled by the ordinary bound, with no use of
an empty shadow face. -/
theorem seven : Seven := by
  intro I X _ _ a hd ha c lo hi hv hc
  by_contra! hn
  have hp : 0 < Fintype.card I := Fintype.card_pos
  by_cases h : 2 ≤ Fintype.card I
  · exact (Triple.small h hd).not_ge (Triple.necessary ha h hv hc hn)
  have hd' : Fintype.card I = 1 := by omega
  have he : Triple.full a ⊆ maximal c (ground a) (Fintype.card I) := by
    intro U hU
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨word_sub a x,word_card ha x⟩,hn x⟩
  have hb := (card_le_card he).trans (maximal_bound _ _ lo hi _ hp hv hc)
  rw [Triple.full_card ha,hd'] at hb
  norm_num at hb

#print axioms seven

end LogRank.Transversal
