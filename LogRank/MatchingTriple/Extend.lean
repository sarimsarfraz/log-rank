module

public import LogRank.MatchingTriple.Project

/-!
# Extending all perfect matchings across the removed pair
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

lemma pull_insert {e : E} (he : e ∉ Q) :
    pull Q (insert e A) = pull Q A := by
  ext c
  have hc : c.val ≠ e := fun h => he (h ▸ c.property)
  simp [mem_pull,hc]

variable [Fintype V] [Fintype E]

omit [Fintype V] in
lemma single (h : A ⊆ P) {v : V} {e : E} (he : e ∈ A) (hv : v ∈ G.ends e)
    (hn : ∀ c ∈ A, c ∈ P → v ∈ G.ends c → c = e) : count G A v = 1 := by
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext c
  constructor
  · intro hc
    obtain ⟨hc,hx⟩ := mem_inter.mp hc
    exact mem_singleton.mpr (hn _ hc (h hc) (incident_iff.mp hx))
  intro hc
  obtain rfl := mem_singleton.mp hc
  exact mem_inter.mpr ⟨he,incident_iff.mpr hv⟩

lemma extend_aux (hA : A ⊆ P) (hab : q.a ∈ A ↔ q.b ∈ A)
    (hv : count G A q.v = 1) (hw : count G A q.w = 1)
    (hp : IsPerfect q.shrink (pull q.labels A)) : IsPerfect G A := by
  intro x
  by_cases hx : x = q.v
  · subst x; exact hv
  by_cases hy : x = q.w
  · subst x; exact hw
  let z : q.Vertex := ⟨x,hx,hy⟩
  have he : count q.shrink (pull q.labels A) z = 1 := hp z
  rw [q.count_eq hA hab] at he
  exact he

/-- A selected contracted edge is expanded to a,b. If it is absent
the doubled edge e is used. The latter case covers isolated pairs. -/
theorem extend (A : Finset q.labels) (hA : IsPerfect q.shrink A) :
    ∃ B : Finset E, IsPerfect G B ∧ pull q.labels B = A := by
  let S := A.image Subtype.val
  have hs : S ⊆ q.labels := image_sub A
  have hP : S ⊆ P := fun _ hc => (q.label.mp (hs hc)).1
  have hb : q.b ∉ q.labels := fun h => (q.label.mp h).2.2 rfl
  have he : q.e ∉ q.labels := fun h => (q.label.mp h).2.1 rfl
  have hb' : q.b ∉ S := fun h => hb (hs h)
  have he' : q.e ∉ S := fun h => he (hs h)
  by_cases ha : q.a ∈ S
  · have hh := (q.label.mp (hs ha)).2.2
    let B := insert q.b S
    have hp : pull q.labels B = A := (pull_insert hb).trans (pull_image A)
    have hB : B ⊆ P := insert_subset q.hb hP
    have h₁ : q.a ∈ B := mem_insert_of_mem ha
    have h₂ : q.b ∈ B := mem_insert_self ..
    have h₃ : q.e ∉ B := fun h => he' ((mem_insert.mp h).resolve_left (q.b_e hh).symm)
    refine ⟨B,q.extend_aux hB (iff_of_true h₁ h₂) ?_ ?_ (hp.symm ▸ hA),hp⟩
    · refine single hB h₁ q.va fun c hc hc' hv => ?_
      exact (q.left _ hc' hv).resolve_left fun h => h₃ (h ▸ hc)
    refine single hB h₂ q.wb fun c hc hc' hw => ?_
    exact (q.right _ hc' hw).resolve_left fun h => h₃ (h ▸ hc)
  let B := insert q.e S
  have hp : pull q.labels B = A := (pull_insert he).trans (pull_image A)
  have hB : B ⊆ P := insert_subset q.he hP
  have h₀ : q.e ∈ B := mem_insert_self ..
  have hab : q.a ∈ B ↔ q.b ∈ B := by
    by_cases hh : q.a = q.b
    · rw [hh]
    simp [B,q.b_e hh,q.a_e hh,ha,hb']
  refine ⟨B,q.extend_aux hB hab ?_ ?_ (hp.symm ▸ hA),hp⟩
  · refine single hB h₀ q.v_e fun c hc hc' hv => ?_
    rcases mem_insert.mp hc with h|h
    · exact h
    exact (q.left _ hc' hv).resolve_right fun he => ha (he ▸ h)
  refine single hB h₀ q.w_e fun c hc hc' hw => ?_
  rcases mem_insert.mp hc with h|h
  · exact h
  exact (q.right _ hc' hw).resolve_right fun he => hb' (he ▸ h)

theorem rank : Matching.rank q.shrink ≤ Matching.rank G :=
  rank_le G q.labels q.shrink q.extend

#print axioms extend
#print axioms rank

end Fork

end Triple

end LogRank.Matching
