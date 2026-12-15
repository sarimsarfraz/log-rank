module

public import LogRank.MatchingTriple.Fork

/-!
# Suppress a doubled edge and reconnect the two free endpoints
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

abbrev Vertex := {x : V // x ≠ q.v ∧ x ≠ q.w}

def labels := (P.erase q.e).erase q.b

lemma label {c : E} : c ∈ q.labels ↔ c ∈ P ∧ c ≠ q.e ∧ c ≠ q.b := by
  simp only [labels,mem_erase]
  tauto

lemma v_e : q.v ∈ G.ends q.e := by rw [q.pair]; simp
lemma w_e : q.w ∈ G.ends q.e := by rw [q.pair]; simp

lemma not_vb (h : q.a ≠ q.b) : q.v ∉ G.ends q.b :=
  disjoint_left.mp (q.apart h) q.va

lemma not_wa (h : q.a ≠ q.b) : q.w ∉ G.ends q.a :=
  fun hw => disjoint_left.mp (q.apart h) hw q.wb

lemma a_e (h : q.a ≠ q.b) : q.a ≠ q.e :=
  fun he => q.not_wa h (he.symm ▸ q.w_e)

lemma b_e (h : q.a ≠ q.b) : q.b ≠ q.e :=
  fun he => q.not_vb h (he.symm ▸ q.v_e)

lemma same (h : q.a = q.b) : G.ends q.b = {q.v,q.w} := by
  apply Eq.symm
  refine eq_of_subset_of_card_le (insert_subset (h ▸ q.va) (singleton_subset_iff.mpr q.wb)) ?_
  rw [G.two,card_pair q.ne]

lemma outside (x : q.Vertex) : x.val ∉ ({q.v,q.w} : Finset V) := by
  simp [x.property.1,x.property.2]

lemma not_e (x : q.Vertex) : x.val ∉ G.ends q.e := by
  rw [q.pair]
  exact q.outside x

lemma different {x : q.Vertex} (hx : x.val ∈ G.ends q.b) : q.a ≠ q.b := by
  intro hh
  rw [q.same hh] at hx
  exact q.outside x hx

lemma ordinary (c : q.labels) (hc : c.val ≠ q.a) (x : V) (hx : x ∈ G.ends c.val) :
    x ≠ q.v ∧ x ≠ q.w := by
  obtain ⟨hp,he,hb⟩ := (q.label).mp c.property
  constructor
  · intro h
    exact hc ((q.left _ hp (h ▸ hx)).resolve_left he)
  intro h
  exact hb ((q.right _ hp (h ▸ hx)).resolve_left he)

variable [Fintype V]

lemma decreases : Fintype.card q.Vertex < Fintype.card V :=
  Fintype.card_subtype_lt (x := q.v) (fun h => h.1 rfl)

/-- The label a represents the old pair a,b. All other labels keep
their old endpoints. -/
def ends (c : q.labels) :=
  univ.filter fun x : q.Vertex => x.val ∈ G.ends c.val ∨
    (c.val = q.a ∧ x.val ∈ G.ends q.b)

lemma ends_two (c : q.labels) : (q.ends c).card = 2 := by
  by_cases hc : c.val = q.a
  · have hd : q.a ≠ q.b := hc ▸ ((q.label).mp c.property).2.2
    obtain ⟨u,hu,h₁⟩ := other q.va
    obtain ⟨z,hz,h₂⟩ := other q.wb
    have hau : u ∈ G.ends q.a := by rw [h₁]; simp
    have hbz : z ∈ G.ends q.b := by rw [h₂]; simp
    let x : q.Vertex := ⟨u,hu.symm,fun he => q.not_wa hd (he ▸ hau)⟩
    let y : q.Vertex := ⟨z,fun he => q.not_vb hd (he ▸ hbz),hz.symm⟩
    have hxy : x ≠ y := fun he => disjoint_left.mp (q.apart hd) hau
      ((show u = z from congrArg Subtype.val he).symm ▸ hbz)
    refine card_eq_two.mpr ⟨x,y,hxy,?_⟩
    ext w
    simp only [ends,mem_filter,mem_univ,true_and,hc,h₁,h₂,mem_insert,mem_singleton,
      w.property.1,w.property.2,false_or,← Subtype.val_inj]
    rfl
  obtain ⟨u,z,huz,he⟩ := card_eq_two.mp (G.two c.val)
  let x : q.Vertex := ⟨u,q.ordinary c hc u (by rw [he]; simp)⟩
  let y : q.Vertex := ⟨z,q.ordinary c hc z (by rw [he]; simp)⟩
  refine card_eq_two.mpr ⟨x,y,fun h => huz (congrArg Subtype.val h),?_⟩
  ext w
  simp only [ends,mem_filter,mem_univ,true_and,hc,false_and,or_false,he,mem_insert,
    mem_singleton,← Subtype.val_inj]
  rfl

def shrink : Network q.Vertex q.labels where
  ends := q.ends
  two := q.ends_two

lemma at_iff {x : q.Vertex} {c : q.labels} :
    x ∈ q.shrink.ends c ↔ x.val ∈ G.ends c.val ∨
      (c.val = q.a ∧ x.val ∈ G.ends q.b) := by simp [shrink,ends]

#print axioms shrink

end Fork

end Triple

end LogRank.Matching
