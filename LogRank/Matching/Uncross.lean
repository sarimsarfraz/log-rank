module
public import LogRank.Matching.Cuts
public import LogRank.MatchingTutte.Main

/-! Uncrossing tight odd sets. A supported matching suffices in the absence of a split. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

variable [Fintype E] {G : Network V E} {M R : Finset E} {S T : Finset V} {x y : E → ℝ}

def Agrees (G : Network V E) (x y : E → ℝ) (S : Finset V) : Prop :=
  ∀ T ⊆ S, Odd T.card → weight G x T = 1 → weight G y T = 1

lemma Respects.tight (h : Respects G x y) (ht : Odd T.card) (he : weight G x T = 1) :
    weight G y T = 1 :=
  sub_eq_zero.mp (h (.inr ⟨T,ht⟩) (sub_eq_zero.mpr he))

lemma Admissible.bound (h : Admissible G x) (ht : Odd T.card) : 1 ≤ weight G x T :=
  h.odd T ht

variable [Fintype V]

@[simp] lemma weight_compl (G : Network V E) (x : E → ℝ) (S : Finset V) :
    weight G x Sᶜ = weight G x S := by rw [weight,cut_compl,weight]

lemma transfer_inter (hx : Admissible G x) (hs : Odd S.card)
    (hsx : weight G x S = 1) (hsy : weight G y S = 1)
    (ha : Agrees G x y S) (hb : Agrees G x y Sᶜ) (hn : ∀ e, x e = 0 → y e = 0)
    (ht : Odd T.card) (htx : weight G x T = 1) (hi : Odd (S ∩ T).card) :
    weight G y T = 1 := by
  have hu : Odd (S ∪ T).card := by
    have := card_inter_add_card_union S T
    rw [Nat.odd_iff] at hs ht hi ⊢
    omega
  have nn (e : E) (_ : e ∈ univ) : 0 ≤ x e * uncross G S T e :=
    mul_nonneg (hx.nonneg e) (uncross_nonneg G S T e)
  have hs' := sum_nonneg nn
  rw [uncross_sum] at hs'
  have hi' := hx.bound hi
  have hu' := hx.bound hu
  have hi₁ : weight G x (S ∩ T) = 1 := by linarith
  have hu₁ : weight G x (S ∪ T) = 1 := by linarith
  have hz : ∀ e ∈ univ, x e * uncross G S T e = 0 := by
    apply (sum_eq_zero_iff_of_nonneg nn).mp
    rw [uncross_sum,hsx,htx,hi₁,hu₁,sub_self]
  have hz' : ∑ e, y e * uncross G S T e = 0 := by
    apply sum_eq_zero
    intro e he
    exact mul_eq_zero.mpr ((mul_eq_zero.mp (hz e he)).imp (hn e) id)
  have hyu := hb (S ∪ T)ᶜ (by rw [compl_union]; exact inter_subset_left)
    (odd_compl hx.even hu) (by rw [weight_compl,hu₁])
  rw [weight_compl] at hyu
  rw [uncross_sum,hsy,ha _ inter_subset_left hi hi₁,hyu] at hz'
  linarith

theorem transfer (hx : Admissible G x) (hs : Odd S.card)
    (hsx : weight G x S = 1) (hsy : weight G y S = 1)
    (ha : Agrees G x y S) (hb : Agrees G x y Sᶜ) (hn : ∀ e, x e = 0 → y e = 0) :
    Respects G x y := by
  rintro (e|⟨T,ht⟩) h
  · exact hn e h
  have he : weight G x T = 1 := sub_eq_zero.mp h
  apply sub_eq_zero.mpr
  change weight G y T = 1
  by_cases hi : Odd (S ∩ T).card
  · exact transfer_inter hx hs hsx hsy ha hb hn ht he hi
  have hi' : Odd (S ∩ Tᶜ).card := by
    have heq : S ∩ Tᶜ = S \ T := by ext; simp
    rw [heq]
    have := card_sdiff_add_card_inter S T
    rw [Nat.odd_iff] at hi hs ⊢
    omega
  rw [← weight_compl G y T]
  exact transfer_inter hx hs hsx hsy ha hb hn (odd_compl hx.even ht)
    (by rw [weight_compl,he]) hi'

omit [Fintype V] in
lemma trivial_weight (hy : Admissible G y) (hs : Odd S.card) (h : ¬1 < S.card) :
    weight G y S = 1 := by
  have ho := Nat.odd_iff.mp hs
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  rw [weight,cut_singleton,hy.degree]

lemma unsplit (hx : Admissible G x)
    (h : ¬ ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧ weight G x S = 1) :
    ∃ M, Good G x M := by
  obtain ⟨M,hm,hp⟩ := supported hx
  refine ⟨M,hm,?_⟩
  rintro (e|⟨S,hs⟩) he
  · change x e = 0 at he
    exact ite_eq_right (show e ∉ M from fun hem => (hp e hem).ne' he)
  apply sub_eq_zero.mpr
  change weight G (vec M) S = 1
  by_cases h₁ : 1 < S.card
  · rw [← weight_compl]
    exact trivial_weight hm.admissible (odd_compl hx.even hs)
      (fun h₂ => h ⟨S,hs,h₁,h₂,sub_eq_zero.mp he⟩)
  exact trivial_weight hm.admissible hs h₁

end LogRank.Matching
