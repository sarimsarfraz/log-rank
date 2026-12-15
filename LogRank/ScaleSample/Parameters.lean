module

public import LogRank.ScaleSample.Regime

/-!
# Uniform transfer parameters for any polynomial budget
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open TransferSize

/-- Uniform precision and growth for the general and linear cases.
The witness tolerance is exactly the required threshold in each case. -/
theorem parameter_choice (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1/1000 ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ L : ℕ, ParameterChoice n c C L := by
  obtain ⟨c,hc,hc',L,hL⟩ := window_choice n
  refine ⟨c,hc,hc',cost,by norm_num [cost],L,?_,?_⟩
  · intro K D R e ξ τ q hk hd hr he he' hx hx' ht ht' hg
    obtain ⟨h,hq⟩ := sizes hd hr he he' hx.le hx' ht ht' (Nat.cast_nonneg (α := ℝ) q)
    obtain ⟨S,hS⟩ := hL hk h.base he h.inv hg
    exact ⟨step ξ,tolerance D R e ξ τ,S,layers R ξ τ,bits ξ,h.regime hk hq hS,
      hS.count,h.terminal hx,(tolerance_eq D R e ξ τ).le⟩
  intro K D R e τ hk hd hr he he' ht ht' hg
  obtain ⟨h,_⟩ := sizes hd hr he he' (le_refl (0:ℝ)) zero_le_one ht ht' (le_refl (0:ℝ))
  obtain ⟨S,hS⟩ := hL hk h.base he h.inv (by simpa using hg)
  refine ⟨tolerance D R e 0 τ,S,bits 0,?_,(tolerance_zero D R e τ).le⟩
  have hq : ((1:ℕ):ℝ) ≤ 2+D+0+1/e+1/(0:ℝ)+log (2*R/τ) := by
    rw [Nat.cast_one]
    exact (by norm_num : (1:ℝ) ≤ 2).trans h.base
  simpa [step,layers] using h.regime hk hq hS

#print axioms parameter_choice

end LogRank.ScaleTransfer.Coord
