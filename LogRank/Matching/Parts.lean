module
public import LogRank.Matching.Transport

/-! Restricting edge sets and their incidence vectors to a contracted network. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

namespace Contract


scoped instance (priority := high) edgeDecEq (G : Network V E) (S : Finset V) :
    DecidableEq (Edge G S) := fun _ _ => Classical.propDecidable _

variable {G : Network V E} {S : Finset V} {M : Finset E} {N : Finset (Edge G S)}

def flat (N : Finset (Edge G S)) : Finset E := N.image Subtype.val

lemma mem_flat {e : E} : e ∈ flat N ↔ ∃ he : Touch G S e, (⟨e,he⟩ : Edge G S) ∈ N := by
  rw [flat,mem_image]
  exact ⟨fun ⟨⟨_,h⟩,hn,he⟩ => by subst e; exact ⟨h,hn⟩,
    fun ⟨h,hn⟩ => ⟨⟨_,h⟩,hn,rfl⟩⟩

@[simp] lemma val_flat {e : Edge G S} : e.val ∈ flat N ↔ e ∈ N :=
  ⟨fun h => (mem_flat.mp h).choose_spec,fun h => mem_flat.mpr ⟨e.property,h⟩⟩

variable [Fintype E]

def part (G : Network V E) (S : Finset V) (M : Finset E) : Finset (Edge G S) :=
  univ.filter fun e => e.val ∈ M

def boundary (N : Finset (Edge G S)) : Finset E := flat N ∩ cut G S

@[simp] lemma mem_part {e : Edge G S} : e ∈ part G S M ↔ e.val ∈ M := by simp [part]

@[simp] lemma part_univ (G : Network V E) (S : Finset V) : part G S univ = univ := by
  ext; simp

@[simp] lemma part_flat (N : Finset (Edge G S)) : part G S (flat N) = N := by
  ext; simp

@[simp] lemma boundary_part (G : Network V E) (S : Finset V) (M : Finset E) :
    boundary (part G S M) = M ∩ cut G S := by
  ext e
  rw [boundary,mem_inter,mem_inter,mem_flat]
  exact ⟨fun ⟨⟨_,h⟩,he⟩ => ⟨mem_part.mp h,he⟩,
    fun ⟨h,he⟩ => ⟨⟨touch_cut he,mem_part.mpr h⟩,he⟩⟩

lemma boundary_eq (hm : part G S M = N) : M ∩ cut G S = boundary N := by
  rw [← hm,boundary_part]

@[simp] lemma res_vec (G : Network V E) (S : Finset V) (M : Finset E) :
    res G S (vec M) = vec (part G S M) := by
  ext; simp [vec]

variable [Fintype V]

lemma degree_part (G : Network V E) (S : Finset V) (M : Finset E) (v : ↥S) :
    (part G S M ∩ incident (net G S) (some v)).card = (M ∩ incident G v.val).card := by
  have hh := degree_res G S (vec M) v
  rw [res_vec,vec_sum,vec_sum] at hh
  exact_mod_cast hh

lemma port_part (G : Network V E) (S : Finset V) (M : Finset E) :
    (part G S M ∩ incident (net G S) none).card = (M ∩ cut G S).card := by
  have hh := port_res G S (vec M)
  rw [res_vec,weight,vec_sum,vec_sum] at hh
  exact_mod_cast hh

lemma boundary_card (N : Finset (Edge G S)) :
    (boundary N).card = (N ∩ incident (net G S) none).card := by
  simpa only [part_flat,boundary] using (port_part G S (flat N)).symm

lemma perfect_part (hm : IsPerfect G M) (ht : (M ∩ cut G S).card = 1) :
    IsPerfect (net G S) (part G S M) := by
  rintro (_|v)
  · exact (port_part ..).trans ht
  exact (degree_part ..).trans (hm v.val)

lemma single (hn : IsPerfect (net G S) N) :
    ∃ e, boundary N = {e} ∧ e ∈ cut G S := by
  obtain ⟨e,he⟩ := card_eq_one.mp ((boundary_card N).trans (hn none))
  exact ⟨e,he,(mem_inter.mp (show e ∈ boundary N by rw [he]; simp)).2⟩

end Contract

end LogRank.Matching
