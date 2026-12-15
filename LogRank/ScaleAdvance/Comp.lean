module

public import LogRank.ScaleModel.Twin
public import LogRank.ScaleModel.ScenarioComparison
public import LogRank.ScaleAffine.Main

/-!
# A single covariance for the current support and every future comparison
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function

/-- It suffices to prove the residual identity on the prepared support itself. -/
def PreparedStein : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] {μ : Law X}
    {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
    {D : Scenario T C} {G R τ δ κ ε : ℝ},
    D.Prepared μ G → b.Checks G R τ δ κ ε → D.Untested μ →
    Stein μ μ D.fields D.r D.w b.B₀ b.m (G*τ)

lemma stein_cost {b : ReplaceData} {G R τ δ κ ε : ℝ} (q : b.Checks G R τ δ κ ε) :
    G*τ+τ+b.ω ≤ b.η := by
  have hg : G+2 ≤ G^4 := (show G+2 ≤ G^2 by nlinarith only [q.twoG]).trans
    (pow_le_pow_right₀ q.G1 (by decide))
  linarith only [q.omegaBound,q.hδ',mul_le_mul_of_nonneg_right hg q.hτ.le,q.step]

theorem comparison_of_stein (hs : PreparedStein) : ScenarioComparison := by
  intro b h X Z _ _ T C μ D hv ho hc
  obtain ⟨G,R,τ,δ,κ,ε,q⟩ := h
  obtain ⟨ν,hν,p⟩ := hv.prepare q
  have h0 : 0 ≤ b.robustRadius := by
    have := b.s.hk0
    unfold ReplaceData.robustRadius
    positivity
  have hu : D.Untested ν := ho.shift hν q.robust
  obtain ⟨Γ,hp,ht,hΔ,hd⟩ := hc ν (hν.mono ((le_add_of_nonneg_right h0).trans q.robust))
  refine ⟨ν,Γ,hp,hν,?_⟩
  intro ρ W _ d hρ hd' guard P hP I J _ _ _ _ hm f g hf hg hf' hg' A hA hguard
  have he := p.valid.shift hρ
  have hb : b.B₀ ≤ b.B₁ := by nlinarith only [q.hB₀,b.s.bound_ge,q.hB₁]
  have ht' := add_nonneg (mul_nonneg (zero_le_one.trans q.G1) q.hτ.le) q.hτ.le
  refine (affine (guard := guard) (P := P) (H := D.fields)
    q.hm q.B1 q.hB₀ hb hd' ht' q.hω.le q.hω' p.valid.residual p.valid.fit
    he.actual he.baseValue (he.recorded q.B1')
    (fun x hx => ((he.chart.bounded x hx).mono q.B1').bound)
    hp ht hΔ hd (p.stein_stable q hρ (hs p q hu)) hP
    hm f g hf hg hf' hg' A hA hguard).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold wordLoss; have := q.B1; positivity)
  linarith only [stein_cost q]

#print axioms comparison_of_stein

end LogRank.ScaleAdvance
