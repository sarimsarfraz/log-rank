module
public import LogRank.ScaleBalance.Trim

/-! A stable bounded factorization for every finite sign matrix and product law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

/-- The cost of each change from the original laws. -/
def charge (K R : ℝ) := K * log R + K/2 + 1

/-- With a budget of at most the fourth root of the regularization parameter,
both second moments remain within `8/b` of the same trace-one reference,
under every further likelihood-ratio change of cost at most `b`. -/
theorem stable_factorization (hm : ∀ x y, (M x y)^2 = 1)
    (hr : (M.rank : ℝ) ≤ R) (p₀ : Law X) (q₀ : Law Y) (hb : 1 ≤ b) (hk : b^4 ≤ K) :
    ∃ (p : Law X) (q : Law Y) (V : Type) (_ : Fintype V)
        (s : X → V → ℝ) (t : Y → V → ℝ) (Θ : Mat V) (L : ℝ),
      Fintype.card V ≤ M.rank ∧ 1 ≤ L ∧ L^2 ≤ R ∧ Θ.PosSemidef ∧ Θ.trace = 1 ∧
      Represents M p q L s t ∧ Change p₀ p (charge K R) ∧ Change q₀ q (charge K R) ∧
      Matched p s Θ b ∧ Matched q t Θ b := by
  obtain ⟨p,q,h⟩ := exists_optimal hm K p₀ q₀
  obtain ⟨V,_,s,t,hd,hg,he,ht⟩ := factorization hm p q
  have hk' : 0 ≤ K := le_trans (by positivity) hk
  have hm' : ∀ y x, (Mᵀ y x)^2 = 1 := fun y x => hm x y
  have hs₁ : hs2 (sample p s) = 1 := by rwa [hs2_tr,sample_gram]
  have ht₁ : hs2 (sample q t) = 1 := by rwa [hs2_tr,sample_gram,← he]
  have hg' : Represents Mᵀ q p (cost Mᵀ q p) t s := by rw [cost_flip]; exact hg.flip
  have h₁ := h.variation hm hk' hg hs₁ ht₁
  have h₂ := h.flip.variation hm' hk' hg' ht₁ hs₁
  obtain ⟨μ,hμ,hμ',hu⟩ := h₁.trim h.row hs₁ ht₁ hb hk
  obtain ⟨ν,hν,hν',hv⟩ := h₂.trim h.col ht₁ hs₁ hb hk
  rw [← he] at hu
  have hcp := cost_bounds hm p q
  refine ⟨μ,ν,V,inferInstance,s,t,second p s,cost M p q,hd,hcp.1,hcp.2.trans hr,
    second_psd _ _,ht,hg.ac hμ hν,hμ'.mono ?_,hν'.mono ?_,hu,hv⟩
  · unfold charge
    linarith only [h.row_KL hm hk' hr]
  · unfold charge
    linarith only [h.flip.row_KL hm' hk' (show ((Mᵀ.rank : ℕ) : ℝ) ≤ R by
      rwa [rank_transpose])]

end LogRank.ScaleBalance
