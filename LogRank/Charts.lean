module
public import LogRank.Charts.Protocol
public import LogRank.Charts.Scale
public import LogRank.Charts.Faithful

/-!
# Transfer from polynomial charts to communication

Only the construction of the charts enters as a hypothesis.
-/

public section
namespace LogRank
open GroupEntropy GroupEntropy.Table
open scoped Classical

theorem finite_group_of_charts (hc : PolynomialCharts) : FiniteGroupTwoThirds := by
  obtain ⟨C,hc⟩ := hc
  refine ⟨Charts.constant C,Charts.constant_one C,?_⟩
  intro G _ _ f
  obtain ⟨P,_,_,ι,_,_,_,ρ,p,F,hi,_,hf,hF,hr⟩ := Charts.factor f
  obtain ⟨Γ,_,_,a,W,ha,hs,hw,hW⟩ := hc P ι ρ.mat hi ρ.inv
  have ht : Charts.Width (ρ.mat ∘ a) ((2*Fintype.card ι)^C) := ⟨W,hw,hW⟩
  have hb := TwoThirds.half_le_log (r := Fintype.card ι) Fintype.card_pos
  obtain ⟨k,hk,hcost⟩ := Charts.protocol hs hs (one_le_pow₀ (by linarith)) ρ.mat
    (f := F) hF ht ht ha ha p p
  refine ⟨k,?_,hcost.trans (Charts.cost C Fintype.card_pos hr)⟩
  simpa only [hf,Function.comp_apply,map_mul] using hk

end LogRank
