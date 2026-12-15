module
public import LogRank.Matching.Colors
public import LogRank.Matching.PairRank

/-! Tight contraction loses at most three dimensions in the joint restriction. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

namespace Contract

variable [Fintype E] {G : Network V E} {S T : Finset V} {x y : E → ℝ} {M : Finset E}
variable [Fintype V] {N : Finset (Edge G S)} {P : Finset (Edge G T)}

lemma paired (ht : T = Sᶜ) (hb : boundary N = boundary P)
    (hn : IsPerfect (net G S) N) (hp : IsPerfect (net G T) P) :
    (vec N,vec P) ∈ (Submodule.span ℝ (points G)).map ((res G S).prod (res G T)) := by
  obtain ⟨M,hM,h₁,h₂⟩ := match_glue ht hb hn hp
  exact ⟨vec M,Submodule.subset_span (show vec M ∈ points G from ⟨M,hM,rfl⟩),
    by simp [h₁,h₂]⟩

/-- The linear span ranks of the two children exceed the parent rank in total
by at most the three boundary coordinates. -/
theorem cut_rank (hc : Cubic G) (hs : Tight G S) :
    rank (net G S) + rank (net G Sᶜ) ≤ rank G + 3 := by
  obtain ⟨C,hC,hcover⟩ := hc.2
  apply pair_bound (Submodule.span ℝ (points G)) ((res G S).prod (res G Sᶜ))
    (points (net G S)) (points (net G Sᶜ)) (fun i => vec (part G Sᶜ (C i)))
  · rintro _ ⟨N,hN,rfl⟩
    obtain ⟨e,he,hs'⟩ := single hN
    obtain ⟨i,hi⟩ := hcover e
    have hq := selected (hC i) hs.compl (show e ∈ cut G Sᶜ by rwa [cut_compl]) hi
    exact ⟨i,paired rfl (he.trans hq.symm) hN (perfect_part (hC i) (hs.compl _ (hC i)))⟩
  rintro _ ⟨P,hP,rfl⟩
  obtain ⟨e,he,hs'⟩ := single hP
  rw [cut_compl] at hs'
  obtain ⟨N,hN,hq⟩ := fill hc hs hs'
  exact ⟨vec N,⟨N,hN,rfl⟩,paired rfl (hq.trans he.symm) hN hP⟩

end Contract

end LogRank.Matching
