module

public import LogRank.MatchingTriple.Extend

/-!
# Cubic graphs suffice to bound rainbow vertices of matching triples
-/

@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E V' E' : Type}

namespace Triple

variable {G : Network V E} {P Q A : Finset E} {M : Fin 3 → Finset E}

variable [Fintype V] [Fintype E]

lemma is_rainbow {v : V} :
    v ∈ rainbow G M ↔ count G (palette M) v = 3 := mem_filter.trans (and_iff_right (mem_univ _))

lemma cannot {v : V} {e a : E} (h : ∀ c ∈ palette M, v ∈ G.ends c → c = e ∨ c = a) :
    v ∉ rainbow G M := by
  have hs : palette M ∩ incident G v ⊆ {e,a} := by
    intro c hc
    obtain ⟨hc,hv⟩ := mem_inter.mp hc
    simpa using h _ hc (incident_iff.mp hv)
  have hk : count G (palette M) v ≤ 2 := (card_le_card hs).trans card_le_two
  exact fun h => by rw [is_rainbow.mp h] at hk; omega

theorem Fork.rainbow_card (q : Fork G (palette M)) :
    (rainbow q.shrink (fun i => pull q.labels (M i))).card = (rainbow G M).card := by
  have he (x : q.Vertex) :
      x ∈ rainbow q.shrink (fun i => pull q.labels (M i)) ↔ x.val ∈ rainbow G M := by
    rw [is_rainbow,is_rainbow,pull_palette,
      q.count_eq Subset.rfl (iff_of_true q.ha q.hb)]
  refine card_bij (fun x _ => x.val) (fun x hx => (he x).mp hx)
    (fun _ _ _ _ h => Subtype.val_injective h) ?_
  intro v hv
  have hn : v ≠ q.v := fun h => cannot q.left (h ▸ hv)
  have hn' : v ≠ q.w := fun h => cannot q.right (h ▸ hv)
  exact ⟨⟨v,hn,hn'⟩,(he _).mpr hv,rfl⟩

/-- Induct by removing the endpoints of one doubled edge. The coloring
descends even when one color is duplicated everywhere. -/
theorem reduce {V E : Type} [Fintype V] [Fintype E] (hc : CubicBound) (G : Network V E) (M : Fin 3 → Finset E)
    (hm : ∀ i, IsPerfect G (M i)) : (rainbow G M).card ≤ 20 * rank G := by
  by_cases hr : ∀ v, v ∈ rainbow G M
  · exact all hc hm hr
  obtain ⟨v,hv⟩ := not_forall.mp hr
  obtain ⟨q⟩ := exists_fork hm hv
  rw [← q.rainbow_card]
  have hh := reduce hc q.shrink (fun i => pull q.labels (M i))
    (fun i => q.project (used M i) (hm i))
  exact hh.trans (Nat.mul_le_mul_left _ q.rank)
termination_by Fintype.card V
decreasing_by exact q.decreases

end Triple

theorem triple_bound (hc : CubicBound) : TripleBound := by
  intro V E _ _ G M hm
  exact Triple.reduce hc G M hm

#print axioms Triple.Fork.rainbow_card
#print axioms triple_bound

end LogRank.Matching
