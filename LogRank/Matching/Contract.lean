module
public import LogRank.Matching.Uncross

/-! Contract the complement of a cut to one vertex and discard the resulting loops. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

namespace Contract


abbrev Vertex (S : Finset V) := Option ↥S

def Touch (G : Network V E) (S : Finset V) (e : E) : Prop :=
  ∃ v ∈ G.ends e, v ∈ S

abbrev Edge (G : Network V E) (S : Finset V) := {e : E // Touch G S e}

def proj (S : Finset V) (v : V) : Vertex S := if h : v ∈ S then some ⟨v,h⟩ else none

variable {S T : Finset V} {G : Network V E}

@[simp] lemma proj_none {v : V} : proj S v = none ↔ v ∉ S := by simp [proj]

@[simp] lemma proj_some {v : V} {u : ↥S} : proj S v = some u ↔ v = u.val := by
  by_cases hv : v ∈ S
  · simp [proj,hv,Subtype.ext_iff]
  simp [proj,hv,show v ≠ u.val from fun he => hv (he.symm ▸ u.property)]

lemma proj_inj {u v : V} (hu : u ∈ S) (h : proj S u = proj S v) : u = v :=
  (proj_some.mp (show proj S v = some ⟨u,hu⟩ by rw [← h,proj_some])).symm

lemma proj_sep (e : Edge G S) {u v : V} (huv : u ≠ v) (he : G.ends e.val = {u,v}) :
    proj S u ≠ proj S v := by
  intro hp
  obtain ⟨w,hw,hs⟩ := e.property
  rw [he,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact huv (proj_inj hs hp)
  exact huv (proj_inj hs hp.symm).symm

def net (G : Network V E) (S : Finset V) : Network (Vertex S) (Edge G S) where
  ends e := (G.ends e.val).image (proj S)
  two e := by
    obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (G.two e.val)
    rw [he,image_insert,image_singleton]
    exact card_eq_two.mpr ⟨_,_,proj_sep e huv he,rfl⟩

def res (G : Network V E) (S : Finset V) : (E → ℝ) →ₗ[ℝ] (Edge G S → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val

@[simp] lemma res_apply (G : Network V E) (S : Finset V) (x : E → ℝ) (e : Edge G S) :
    res G S x e = x e.val := rfl

@[simp] lemma vertex_card (S : Finset V) : Fintype.card (Vertex S) = S.card + 1 := by
  rw [Fintype.card_option,Fintype.card_coe]

variable [Fintype V]

def pull (S : Finset V) (A : Finset (Vertex S)) : Finset V :=
  univ.filter fun v => proj S v ∈ A

@[simp] lemma mem_pull {v : V} {A : Finset (Vertex S)} : v ∈ pull S A ↔ proj S v ∈ A :=
  by simp [pull]

@[simp] lemma pull_none (S : Finset V) : pull S {none} = Sᶜ := by ext; simp

@[simp] lemma pull_some (v : ↥S) : pull S {some v} = {v.val} := by ext; simp

lemma pull_card {A : Finset (Vertex S)} (h : none ∉ A) :
    (pull S A).card = A.card := by
  apply card_bij (fun v _ => proj S v) (fun _ hv => mem_pull.mp hv)
  · intro u hu v _ he
    refine proj_inj ?_ he
    by_contra hn
    exact h ((proj_none.mpr hn) ▸ mem_pull.mp hu)
  rintro (_|v) hv
  · contradiction
  exact ⟨v.val,mem_pull.mpr (by rwa [show proj S v.val = some v from proj_some.mpr rfl]),
    proj_some.mpr rfl⟩

lemma realize (ht : T ⊆ S) : ∃ A, pull S A = T ∧ A.card = T.card := by
  refine ⟨T.image (proj S),?_,card_image_of_injOn (fun a ha _ _ => proj_inj (ht ha))⟩
  ext v
  rw [mem_pull,mem_image]
  exact ⟨fun ⟨_,hu,he⟩ => proj_inj (ht hu) he ▸ hu,fun hv => ⟨v,hv,rfl⟩⟩

end Contract

end LogRank.Matching
