module
public import LogRank.ScalePrice.Extract
public import LogRank.ScaleCuts.Consequences

/-! The complete set of five model estimates from the two transfer statements. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

/-- The extraction rate is fixed independently of every size and precision. -/
lemma choose_rate (hc : 0 < c) :
    ∃ α, 0 < α ∧ gaugeRate α ≤ base/100 ∧ 11*gaugeRate α ≤ c*base := by
  have := base_positive
  let b := min (base/100) (c*base/11)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  refine ⟨b/10^9,by positivity,?_⟩
  rw [show gaugeRate (b/10^9) = b by unfold gaugeRate; ring]
  exact ⟨min_le_left _ _,by unfold b; linarith only [min_le_right (base/100) (c*base/11)]⟩

theorem estimates {E : ℝ} {Ll : ℕ}
    (h : Transfer c A Lt) (hc : 0 < c) (hA : 0 ≤ A)
    (hl : LinearTransfer E Ll) (hE : 0 ≤ E) :
    ∃ (α C : ℝ) (L : ℕ), Estimates α C L := by
  obtain ⟨α,hα,ha,hg⟩ := choose_rate hc
  obtain ⟨P,l,hP,hn,hp⟩ := pencils hl hE
  let C := max P (sufficient A)
  have he : P ≤ C := le_max_left _ _
  obtain ⟨m,hm⟩ := extraction h hA (show sufficient A ≤ C from le_max_right _ _) hα ha hg
  exact ⟨α,C,max l m,hα,ha,hP.trans he,hn.trans (le_max_left _ _),
    hm _ (le_max_right _ _),hp he (le_max_left _ _)⟩

end LogRank.ScalePrice
