module
public import LogRank.Matching.Parts

/-! Gluing along a shared boundary. Defects at the contracted vertex are allowed. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

namespace Contract

variable [Fintype E] {G : Network V E} {S T : Finset V} {x y : E → ℝ} {M : Finset E}
variable [Fintype V] {N : Finset (Edge G S)} {P : Finset (Edge G T)}

lemma part_union (ht : T = Sᶜ) (hb : boundary N = boundary P) :
    part G S (flat N ∪ flat P) = N := by
  ext e
  rw [mem_part,mem_union,val_flat]
  apply or_iff_left_of_imp
  intro hp
  have h₁ : e.val ∈ cut G S := touch_both.mp ⟨e.property, by
    rw [← ht]
    exact (mem_flat.mp hp).choose⟩
  have h₂ : e.val ∈ cut G T := by rwa [ht,cut_compl]
  have he : e.val ∈ boundary N := by rw [hb]; exact mem_inter.mpr ⟨hp,h₂⟩
  exact val_flat.mp (mem_inter.mp he).1

theorem glue (ht : T = Sᶜ) (hb : boundary N = boundary P) :
    ∃ M, part G S M = N ∧ part G T M = P :=
  ⟨flat N ∪ flat P,part_union ht hb,by
    rw [union_comm]
    exact part_union (by rw [ht,compl_compl]) hb.symm⟩

lemma inside (h : part G S M = N) (hn : ∀ v : ↥S,
    (N ∩ incident (net G S) (some v)).card = 1) (v : V) (hv : v ∈ S) :
    (M ∩ incident G v).card = 1 := by
  rw [← degree_part G S M ⟨v,hv⟩,h]
  exact hn _

theorem perfect (ht : T = Sᶜ) (hm : part G S M = N) (hm' : part G T M = P)
    (hn : ∀ v : ↥S, (N ∩ incident (net G S) (some v)).card = 1)
    (hp : ∀ v : ↥T, (P ∩ incident (net G T) (some v)).card = 1) :
    IsPerfect G M := by
  intro v
  by_cases hv : v ∈ S
  · exact inside hm hn v hv
  exact inside hm' hp v (by rwa [ht,mem_compl])

lemma match_glue (ht : T = Sᶜ) (hb : boundary N = boundary P)
    (hn : IsPerfect (net G S) N) (hp : IsPerfect (net G T) P) :
    ∃ M, IsPerfect G M ∧ part G S M = N ∧ part G T M = P := by
  obtain ⟨M,hM,hM'⟩ := glue ht hb
  exact ⟨M,perfect ht hM hM' (fun v => hn _) (fun v => hp _),hM,hM'⟩

omit [Fintype V] in
lemma respects_part (hm : part G S M = N) (hn : Good (net G S) (res G S x) N) :
    Respects (net G S) (res G S x) (res G S (vec M)) := by
  rw [res_vec,hm]
  exact hn.respects

omit [Fintype V] in
lemma vanish (hm : part G S M = N) (hn : Good (net G S) (res G S x) N)
    (e : E) (he : x e = 0) (hs : Touch G S e) : vec M e = 0 :=
  respects_part hm hn (.inl ⟨e,hs⟩) he

lemma good_glue (hx : Admissible G x) (hs : Odd S.card) (hw : weight G x S = 1)
    (ht : T = Sᶜ) (hb : boundary N = boundary P)
    (hn : Good (net G S) (res G S x) N) (hp : Good (net G T) (res G T x) P) :
    ∃ M, Good G x M := by
  obtain ⟨M,hM,hM₁,hM₂⟩ := match_glue ht hb hn.perfect hp.perfect
  refine ⟨M,hM,transfer hx hs hw ?_ (agrees (respects_part hM₁ hn)) ?_ ?_⟩
  · rw [weight,vec_sum,boundary_eq hM₁,boundary_card,hn.perfect,Nat.cast_one]
  · rw [← ht]
    exact agrees (respects_part hM₂ hp)
  intro e he
  obtain ⟨v,hv⟩ := edge_exists G e
  have hv' := mem_incident.mp hv
  by_cases h : v ∈ S
  · exact vanish hM₁ hn e he ⟨v,hv',h⟩
  exact vanish hM₂ hp e he ⟨v,hv',by rwa [ht,mem_compl]⟩

end Contract

end LogRank.Matching
