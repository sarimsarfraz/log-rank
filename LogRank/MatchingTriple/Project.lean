module

public import LogRank.MatchingTriple.Shrink

/-!
# The incidence bijection at every surviving vertex
-/

@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E V' E' : Type}

namespace Triple

variable {G : Network V E} {P Q A : Finset E} {M : Fin 3 → Finset E}

namespace Fork

variable (q : Fork G P)

def labelMap (c : E) := if c = q.b then q.a else c

lemma labelMap_b : q.labelMap q.b = q.a := ite_eq_left rfl

lemma labelMap_other {c : E} (hc : c ≠ q.b) : q.labelMap c = c := ite_eq_right hc

lemma labelMap_inj (x : q.Vertex) {c d : E} (hc : x.val ∈ G.ends c)
    (hd : x.val ∈ G.ends d) (he : q.labelMap c = q.labelMap d) : c = d := by
  by_cases h : c = q.b
  · subst c
    by_cases h' : d = q.b
    · exact h'.symm
    rw [q.labelMap_b,q.labelMap_other h'] at he
    exact (disjoint_left.mp (q.apart (q.different hc)) (he.symm ▸ hd) hc).elim
  by_cases h' : d = q.b
  · subst d
    rw [q.labelMap_other h,q.labelMap_b] at he
    exact (disjoint_left.mp (q.apart (q.different hd)) (he ▸ hc) hd).elim
  rwa [q.labelMap_other h,q.labelMap_other h'] at he

variable [Fintype V] [Fintype E]

lemma image_incident (ha : A ⊆ P) (hab : q.a ∈ A ↔ q.b ∈ A) (x : q.Vertex) :
    (pull q.labels A ∩ incident q.shrink x).image Subtype.val =
      (A ∩ incident G x.val).image q.labelMap := by
  ext c
  constructor
  · intro hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    obtain ⟨hd,hx⟩ := mem_inter.mp hd
    have hd' := mem_pull.mp hd
    rcases (q.at_iff).mp (incident_iff.mp hx) with hv|⟨hd₁,hv⟩
    · exact mem_image.mpr ⟨d.val,mem_inter.mpr ⟨hd',incident_iff.mpr hv⟩,
        q.labelMap_other ((q.label).mp d.property).2.2⟩
    exact mem_image.mpr ⟨q.b,mem_inter.mpr
      ⟨hab.mp (hd₁ ▸ hd'),incident_iff.mpr hv⟩,q.labelMap_b.trans hd₁.symm⟩
  intro hc
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
  obtain ⟨hd,hx⟩ := mem_inter.mp hd
  have hv := incident_iff.mp hx
  by_cases hb : d = q.b
  · subst d
    have hh := q.different hv
    let C : q.labels := ⟨q.a,q.label.mpr ⟨q.ha,q.a_e hh,hh⟩⟩
    exact mem_image.mpr ⟨C,mem_inter.mpr ⟨mem_pull.mpr (hab.mpr hd),
      incident_iff.mpr (q.at_iff.mpr (Or.inr ⟨rfl,hv⟩))⟩,q.labelMap_b.symm⟩
  have he : d ≠ q.e := fun h => q.not_e x (h ▸ hv)
  let C : q.labels := ⟨d,q.label.mpr ⟨ha hd,he,hb⟩⟩
  exact mem_image.mpr ⟨C,mem_inter.mpr ⟨mem_pull.mpr hd,
    incident_iff.mpr (q.at_iff.mpr (Or.inl hv))⟩,(q.labelMap_other hb).symm⟩

theorem count_eq (ha : A ⊆ P) (hab : q.a ∈ A ↔ q.b ∈ A) (x : q.Vertex) :
    count q.shrink (pull q.labels A) x = count G A x.val := by
  have hi : Set.InjOn q.labelMap ↑(A ∩ incident G x.val : Finset E) := by
    intro c hc d hd
    exact q.labelMap_inj x (incident_iff.mp (mem_inter.mp hc).2)
      (incident_iff.mp (mem_inter.mp hd).2)
  have he := congrArg Finset.card (q.image_incident ha hab x)
  rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injOn hi] at he
  unfold count
  convert he using 2
  ext e
  simp only [mem_inter]

lemma project (ha : A ⊆ P) (hm : IsPerfect G A) :
    IsPerfect q.shrink (pull q.labels A) := by
  intro x
  change count q.shrink (pull q.labels A) x = 1
  rw [q.count_eq ha (paired q hm ha)]
  exact hm x.val

#print axioms count_eq
#print axioms project

end Fork

end Triple

end LogRank.Matching
