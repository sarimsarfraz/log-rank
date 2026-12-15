module
public import LogRank.TangentArity.Flat
public import LogRank.TangentStates.Comparison

/-! The two-state comparison applied directly after conditioning. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open TangentStates

variable {X V Z Y W : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype W]
  [DecidableEq Z] [DecidableEq V] {μ ν : Law X}
  {a : Signal μ V} {T : Matrix (Z × Y) V ℝ}
  {k P c r δ M α : ℝ}

lemma compare (b : Signal μ Z) (a : Signal μ V) (D : Matrix W (Z × V) ℝ)
    (hD : Op D P) (hp : 0 < P)
    (h : Rare (b.prod a).ensemble.state (b.independent a).ensemble.state M α)
    (hi : μ.E (fun y => μ.E (fun x => vnorm (D *ᵥ prodVec (b.v x) (a.v y))^2)) ≤
      P^2 * (1/M)) :
    μ.E (fun x => vnorm (D *ᵥ prodVec (b.v x) (a.v x))^2) ≤ P^2 * M^(-α) := by
  let G := (P⁻¹ • D)ᵀ * (P⁻¹ • D)
  have hg : Contractive G := of_dom_one (gram_psd _) (fun v => by
    rw [quad_one]
    unfold G
    rw [quad_gram]
    exact (normalize hD hp).small _)
  simp_rw [normalize_quad D hp,Law.E_mul_left] at hi ⊢
  have ht : (G * (b.independent a).ensemble.state.A).trace ≤ 1/M := by
    rw [← (b.independent a).ensemble.mean_test]
    change (μ.samples Bool).E (fun w => quad G (prodVec (b.v (w true)) (a.v (w false)))) ≤ _
    rw [samples_bool μ (fun x y => quad G (prodVec (b.v x) (a.v y)))]
    exact le_of_mul_le_mul_left hi (pow_pos hp 2)
  have hw := h G hg ht
  rw [← (b.prod a).ensemble.mean_test] at hw
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

def relaw (a : Signal μ V) (ht : Change μ ν c) : Signal ν V where
  v := a.v
  unit x hx := a.unit x ((show Shift μ ν c from ht).support hx)

theorem no_hits (h : Flat a T c)
    (hk : 2 ≤ k) (hl : 384 ≤ log k) (hc : Scalar μ k 1 a.v)
    (ht : Change μ ν (k^(1/2:ℝ))) (hT : Op T P) (hp : 0 < P)
    (hR : RowCap T r) (hr : 0 ≤ r) (hn : 0 ≤ c) (hd : 0 < δ)
    (b : Signal ν Z) (hb : ∀ x, 0 < ν x → Hit T δ (a.v x) (b.v x))
    (hrare : Rare (b.prod (relaw a ht)).ensemble.state
      (b.independent (relaw a ht)).ensemble.state M α)
    (hx : c*(r*P^2) + P^6*(2*k^(-(1/6:ℝ))) ≤ δ^2 * ((P^2)^2*(1/M)))
    (hy : (P^2)^2 * M^(-α) < δ^4) : False := by
  let u := relaw a ht
  have hhi (x) (hs : 0 < ν x) :
      δ^4 ≤ vnorm (inspect T *ᵥ prodVec (b.v x) (u.v x))^2 :=
    (hb x hs).success hd (b.unit _ hs) (u.unit _ hs)
  have hh := compare b u _ (inspect_op hT) (pow_pos hp 2) hrare
  refine (not_le_of_gt hy) ((ν.le_E_of_forall_le hhi).trans (hh ?_))
  refine ν.E_le_of_forall_le fun y hs => ?_
  exact le_of_mul_le_mul_left ((h.independent hk hl hc ht hT hp hR hr hn hd b hb
    (u.unit y hs)).trans hx) (pow_pos hd 2)

end LogRank.TangentArity.Cut

