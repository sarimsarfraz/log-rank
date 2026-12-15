module

public import LogRank.ScaleJoin.Sum

/-!
# Transfer for high and low slots with an observation gauge on the low product
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

attribute [local instance] slotsFinite classicalSum

/-- Transfer with no extra loss from joining the two families, including
when one or both families are empty. -/
theorem joined {c C : ℝ} {L : ℕ} (h : Transfer c C L) : Joined c C L := by
  intro X V U I J _ _ _ _ _ W S _ _ K D R e ξ τ
    hk hd hr he he' hξ hξ' hτ hτ' hlog hv hu hdim μ A N M v u w t ha hn hm htest
  have hr₀ : 0 ≤ R := le_trans (by norm_num) hr
  have hs : (2 + D + Fintype.card (J ⊕ I) + 1/e + 1/ξ + log (2*R/τ))^L ≤ log K := by
    rw [Fintype.card_sum,Nat.cast_add,add_comm (Fintype.card J : ℝ),← add_assoc]
    exact hlog
  have hf : (Fintype.card (∀ k, slots W S k) : ℝ) ≤ K^D := by
    rw [Fintype.card_congr (split W S)]
    exact hdim
  have hreal (x) (hx : 0 < μ x) :
      vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (observe W M).adm (product (join (w x) (t x))) ∧
        τ ≤ |product (join (w x) (t x)) ⬝ᵥ
          (A.submatrix (split W S) id *ᵥ prodVec (v x) (u x))| := by
    obtain ⟨h₁,h₂,h₃,_,h₄,h₅⟩ := htest x hx
    refine ⟨h₁,h₂,admit_join h₃ h₄,?_⟩
    rwa [product_join,pair_rows]
  obtain ⟨u',hu',hμ⟩ := h (I := J ⊕ I) (W := slots W S) hk hd hr he he' hξ hξ' hτ hτ'
    hs hv hu hf μ (A.submatrix (split W S) id) N (observe W M) v u
    (fun x => join (w x) (t x)) (bound_rows _ ha) hn (cost_pull _ (cost_id _ hr₀ hm)) hreal
  obtain ⟨x₀,hx₀⟩ := μ.exists_pos
  have h₀ := (htest x₀ hx₀).2.2.2.2.1
  refine ⟨u',hu',hμ.trans_le (μ.prob_mono ?_)⟩
  rintro x ⟨f,hf',ht⟩
  exact transfer_split A (prodVec (v x) u') h₀ hf' ht

#print axioms joined

end LogRank.ScaleJoin
