module
public import LogRank.ScaleModel.WeakPlan

/-! Extracting a positive lower-dimensional correlation from the diffuse part of a test. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
namespace WeakPlan
variable {s : Stage} {a : Allowance} {p : ℕ} {d e z P S B t R θ δ : ℝ}
  (q : WeakPlan s a p d e z P S B t R θ δ)
  {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {h w : X → H → ℝ} {A F : Coeff p U H Z}

include q

theorem diffuse (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hF : Op F (P*S^p)) (hA : Op (canonical A) (P*S^p))
    (hu : Bdd μ u 1) (hh : Bdd μ h 1) (hw : Bdd μ w 1)
    (hf : ∀ x, 0 < μ x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    {G : Mat H} (hG : Op G 1)
    (hv : Scalar μ s.K base (fun x => G *ᵥ w x))
    (hu' : Scalar μ s.K base (fun x => power p (u x)))
    (hvh : Mixed μ s.K base (fun x => G *ᵥ w x) h)
    (hs : Spread μ (fun x => G *ᵥ w x) t⁻¹)
    (ht : θ/4 ≤ signedCut μ F A u (fun x => G *ᵥ w x) h) :
    ∃ (ν : Law X) (y : X → H → ℝ), Shift μ ν (s.K^(base/2)+s.K^(base/32)) ∧
      a.term ν y ∧ δ ≤ ν.E (fun x => w x ⬝ᵥ y x) := by
  obtain ⟨N,Q,hn,hq,hn',hq'⟩ := q.gauges hd he hz hF hA
  have hU := word_card_le q.hd hd (le_rfl : p ≤ p)
  have hHU : (Fintype.card H:ℝ)*Fintype.card (Word U p) ≤ s.K^s.D := by
    rw [mul_comm]
    exact (mul_le_mul hU he (by positivity) (zero_le_one.trans (one_le_pow₀ q.hd))).trans q.dimH
  have hp := q.ht
  have hσ := (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hp.le)).trans q.dimension
  obtain ⟨ν,T,r,g,hν,hT,hr,hg,hacc,hst,hlo⟩ :=
    single_cut s.extract q.cut (he.trans q.dimH') (hU.trans q.dimU) hHU
      hA hF q.raw hn hq hn' hq' hu hh hw hG hf ha hv hu' hvh hs (by positivity)
      q.spread hσ ht
  have hM := s.hm
  have hP := q.hP
  have hS := q.hS
  have hB := q.hB
  have hA' := hA.mono (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans hP) hM) (pow_nonneg (zero_le_one.trans hS) p))
  obtain ⟨ρ,y,hρ,hy,hpair⟩ := postprocess (q.pair.preparation hU he he) q.ht q.hδ
    (by positivity) (by positivity) le_rfl q.restrict q.mean (by positivity) hS q.degree
    hA' hA hT (hw.shift hν) hr hg hacc hst (q.prec.trans hlo.le)
  have hwid : responseWidth p (Fintype.card U) ≤ a.d := by
    refine le_trans ?_ q.width
    unfold responseWidth
    gcongr
  have hsl : 0 ≤ responseSlope p S := by
    have := slotFactor_ge p
    unfold responseSlope
    positivity
  exact ⟨ρ,y,hν.trans hρ,a.admit_term hy hwid q.high q.cap hsl q.slope,hpair⟩

end WeakPlan
end LogRank.ScaleModel
