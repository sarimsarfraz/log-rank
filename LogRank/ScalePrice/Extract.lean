module
public import LogRank.ScalePrice.Margins
public import LogRank.ScaleTransfer.Regularization

/-! The product transfer gives correlation after single-position subtraction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

/-- The constant in the target can be enlarged before the threshold
degree is chosen. This lets the four pencil estimates use the same constants. -/
theorem extraction (h : Transfer c A Lt) (hA : 0 ≤ A) (hC : sufficient A ≤ C)
    (hα : 0 < α) (ha : gaugeRate α ≤ base/100) (hc : 11*gaugeRate α ≤ c*base) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → Extract α C L := by
  obtain ⟨Lr,hr⟩ := regularization
  obtain ⟨Lp,hp⟩ := ScaleProduct.regular_products
  obtain ⟨L₀,h₀⟩ := exponent (rate_pos hα) (sufficient_nonneg hA hC) Lr Lp Lt
  refine ⟨L₀,?_⟩
  intro L hl X V U I J _ _ _ _ _ W S _ _ K D R ξ τ hk hd hR hx hx' ht ht' hsize
    hv hu hi μ F N M v u w t hF hN hM hs hreg hdisc
  have hh : Data D R (Fintype.card I) (Fintype.card J) ξ τ :=
    ⟨hd,hR,by positivity,by positivity,hx,hx',ht,ht'⟩
  obtain ⟨B,hb,h16,hr',hp',ht''⟩ := h₀ L hl hh.size_low hsize
  have hm := hh.margins hα ha hc hA hC hk hb h16 hr' hp' ht''
  exact extract_point hm hr hp (ScaleJoin.joined h) hv hu hi
    ⟨by linarith only [hR],hF⟩ hN hM hs hreg hdisc

end LogRank.ScalePrice
