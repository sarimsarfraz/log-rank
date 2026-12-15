module
public import LogRank.Matching.Contract

/-! The cut and degree equations on contraction, including the new vertex. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

namespace Contract

variable [Fintype E] {G : Network V E} {S T : Finset V} {x y : E → ℝ} {M : Finset E}

local instance (priority := high) vertexDecEq (S : Finset V) : DecidableEq (Vertex S) :=
  fun _ _ => Classical.propDecidable _

lemma touch_cut {e : E} (he : e ∈ cut G S) : Touch G S e := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.ends e ∩ S).card by rw [mem_cut.mp he]; decide)
  exact ⟨v,(mem_inter.mp hv).1,(mem_inter.mp hv).2⟩

variable [Fintype V]

lemma touch_both {e : E} : Touch G S e ∧ Touch G Sᶜ e ↔ e ∈ cut G S := by
  refine ⟨?_,fun h => ⟨touch_cut h,touch_cut (by rwa [cut_compl])⟩⟩
  obtain ⟨u,v,h,he⟩ := card_eq_two.mp (G.two e)
  rw [crosses h he]
  simp only [Touch,he,mem_insert,mem_singleton,mem_compl]
  rintro ⟨⟨w,hw,hs⟩,⟨z,hz,ht⟩⟩
  rcases hw with rfl|rfl <;> rcases hz with rfl|rfl <;> tauto

lemma touch_pull {e : E} {A : Finset (Vertex S)} (he : e ∈ cut G (pull S A)) :
    Touch G S e := by
  obtain ⟨u,v,h,hn⟩ := card_eq_two.mp (G.two e)
  rw [crosses h hn, mem_pull, mem_pull] at he
  by_cases hu : u ∈ S
  · exact ⟨u,by simp [hn],hu⟩
  by_cases hv : v ∈ S
  · exact ⟨v,by simp [hn],hv⟩
  simp [proj_none.mpr hu,proj_none.mpr hv] at he

lemma crosses_iff {e : Edge G S} {A : Finset (Vertex S)} :
    e ∈ cut (net G S) A ↔ e.val ∈ cut G (pull S A) := by
  obtain ⟨u,v,h,hn⟩ := card_eq_two.mp (G.two e.val)
  have he : (net G S).ends e = {proj S u,proj S v} := by
    ext w
    simp [net,hn]
  rw [crosses (proj_sep e h hn) he,crosses h hn,mem_pull,mem_pull]

lemma weight_res (G : Network V E) (S : Finset V) (x : E → ℝ) (A : Finset (Vertex S)) :
    weight (net G S) (res G S x) A = weight G x (pull S A) := by
  apply sum_bij (fun e _ => e.val) (fun e h => crosses_iff.mp h)
    (fun _ _ _ _ he => Subtype.ext he) _ (fun _ _ => rfl)
  exact fun e he => ⟨⟨e,touch_pull he⟩,crosses_iff.mpr he,rfl⟩

lemma degree_res (G : Network V E) (S : Finset V) (x : E → ℝ) (v : ↥S) :
    ∑ e ∈ incident (net G S) (some v), res G S x e = ∑ e ∈ incident G v.val, x e := by
  rw [← cut_singleton,← cut_singleton]
  exact (weight_res G S x {some v}).trans (by rw [pull_some,weight])

lemma port_res (G : Network V E) (S : Finset V) (x : E → ℝ) :
    ∑ e ∈ incident (net G S) none, res G S x e = weight G x S := by
  rw [← cut_singleton]
  exact (weight_res G S x {none}).trans (by rw [pull_none,weight_compl])

lemma admissible (hx : Admissible G x) (hs : Odd S.card) (hw : weight G x S = 1) :
    Admissible (net G S) (res G S x) := by
  refine ⟨fun e => hx.nonneg e.val,?_,?_⟩
  · rintro (_|v)
    · rw [port_res,hw]
    rw [degree_res,hx.degree]
  have h (A : Finset (Vertex S)) (ha : Odd A.card) (hn : none ∉ A) :
      1 ≤ weight (net G S) (res G S x) A := by
    rw [weight_res]
    exact hx.bound (by rwa [pull_card hn])
  intro A ha
  by_cases hn : none ∈ A
  · have hv : Even (Fintype.card (Vertex S)) := by
      rw [vertex_card,Nat.even_iff]
      rw [Nat.odd_iff] at hs
      omega
    rw [← cut_compl]
    exact h Aᶜ (odd_compl hv ha) (by simpa)
  exact h A ha hn

lemma agrees (h : Respects (net G S) (res G S x) (res G S y)) : Agrees G x y S := by
  intro T ht ho he
  obtain ⟨A,rfl,ha⟩ := realize ht
  rw [← weight_res] at he ⊢
  exact h.tight (by rwa [ha]) he

end Contract

end LogRank.Matching
