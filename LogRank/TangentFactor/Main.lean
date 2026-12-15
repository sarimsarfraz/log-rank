module
public import LogRank.TangentFactor.Costs
public import LogRank.ScalePrice.Complete
public import LogRank.ScaleTransfer.Regularization

/-!
# A small first factor from the arity inverse theorem
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Prune

/-- Only the lower-degree threshold and the overlap exponent change.
The arity range and marginal exponent are preserved. -/
theorem small_of_inverse {B H A : ℕ} (_hb : 1 ≤ B) (_hh : 1 ≤ H) (_ha : 1 ≤ A)
    (h : Inverse B H A) :
    ∃ H' A' : ℕ, H ≤ H' ∧ A ≤ A' ∧ SmallInverse B H' A' := by
  obtain ⟨_,C,L,_,_,hC,_,_,_,_,_,hmulti⟩ := ScaleCuts.all_estimates
  obtain ⟨G,hreg⟩ := ScaleTransfer.regularization
  obtain ⟨n,hn⟩ := (Prune.Poly.needM (B := B) (zero_le_one.trans hC)).bound
  obtain ⟨t,ht⟩ := (Prune.Poly.needK (B := B) A L G).bound
  let H' := H+n+t
  have hh : H ≤ H' := by unfold H'; omega
  refine ⟨H',A+4,hh,by omega,?_⟩
  intro X U _ _ _ μ a K D e m hk hd he he' hm hK hmin hmax hiso hscalar hgap
  have h₁ : 1 ≤ 2+D/e := by
    have h0 : 0 ≤ D/e := div_nonneg (zero_le_one.trans hd) he.le
    linarith
  have h₂ : 2+D/e ≤ 2+D/e+log (2+log K) :=
    le_add_of_nonneg_right (log_nonneg (by linarith only [log_nonneg (by linarith : 1 ≤ K)]))
  have h₃ : 1 ≤ 2+D/e+log (m:ℝ) := h₁.trans (le_add_of_nonneg_right (log_natCast_nonneg _))
  obtain ⟨j,W,hW,F,hj,hj',_,hF,hg,hp⟩ := h a hk hd he he'
    ((pow_le_pow_right₀ (h₁.trans h₂) hh).trans hm)
    ((pow_le_pow_right₀ h₃ hh).trans hK) hmin hmax hiso hscalar hgap
  let p : Prune.Param B := ⟨D,e,m,j,hd,he,he',hj,hj'⟩
  have hpM : p.needM C ≤ log p.m := (hn p).trans
    ((pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ _).trans
      ((pow_le_pow_right₀ (h₁.trans h₂) (show n ≤ H' by unfold H'; omega)).trans hm))
  have hpK : p.needK A L G ≤ log K := (ht p).trans
    ((pow_le_pow_right₀ h₃ (show t ≤ H' by unfold H'; omega)).trans hK)
  have hk0 : 0 < K := by linarith only [hk]
  have hu : 0 < (Fintype.card U:ℝ) := lt_of_lt_of_le (by positivity) hmin
  have hc := Prune.Param.budget (zero_le_one.trans hC) hk hu hpM hpK
  obtain ⟨ρ,hρ,hpair⟩ := hc.keep hmulti hreg hmax a hF hg hp
  exact ⟨ρ,hρ.change,j,hj,hj',hpair⟩

end LogRank.TangentArity

