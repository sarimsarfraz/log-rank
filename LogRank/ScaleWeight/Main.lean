module
public import LogRank.ScaleWeight.Freeze

/-! Single-cut subtraction, with its own tests for the subsequent replacement. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

open ScaleTransfer.Coord
variable {y : U → ℝ} {f : X → W → ℂ} {g : X → Z → ℂ} {t : Z → ℂ}
  {N : Gauge U} {Q P ε : ℝ}

/-- A subtraction map approximates the independent term on the original data.
It can also be replaced by the original map against any stable complement on
any allowed subsequent law. -/
structure Correction (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → W → ℝ) (z : X → Z → ℝ) (K a b P Q κ : ℝ)
    (C D : Matrix (W × Z) (V × U) ℝ) (N : Gauge U) : Prop where
  cheap : Cheap μ u K a b Q N
  op : Op D (P^4)
  approx : |common μ D v u w z - apart μ C v u w z| ≤ 2*κ
  replace : ∀ (ν : Law X), Change μ ν (K^(b/2)) → ∀ y, N.adm y →
    ∀ (f : X → W → ℂ) (g : X → Z → ℂ) (t : Z → ℂ),
      (∀ x, 0 < ν x → cnorm (f x) ≤ 1) → cnorm t ≤ 1 →
      Replaces ν g t (K^(-(b/1024))) →
      ν.E (fun x => ‖evalPair D (v x) y (f x) (g x) -
        evalPair C (v x) y (f x) t‖) ≤ 19*κ

theorem one_cut (h : Budget K a b B D Q T L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : Bdd μ w 1) (hz : Bdd μ z 1)
    (hsv : Scalar μ K b v) (hsu : Scalar μ K b u)
    (hm : ScaleTransfer.Mixed μ K b v w)
    (hσ : 0 ≤ σ) (hsp : Spread μ v σ) (hs : (Fintype.card W:ℝ)*σ ≤ T^2)
    (hi : (Fintype.card Z:ℝ) ≤ K^D) (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hC : Op C R) (hp : R + (R/κ)^4 ≤ κ*Q) :
    ∃ (A : Matrix (W × Z) (V × U) ℝ) (N : Gauge U),
      Correction μ v u w z K a b (R/κ) Q κ C A N := by
  obtain ⟨d,N,hd,hN,he,hs⟩ := subtract h g hv hu hw hz hsv hsu hm hσ hsp hs hi hd hk hk' hC hp
  refine ⟨d.matrix,N,hN,d.op hd,he,?_⟩
  intro ν hν y hy f r t hf ht hr
  have hk₀ : 0 < K := by linarith [h.room.two]
  have hh := replace_sum hd (fun x hx => hv x (hν.ac x hx)) hy.1 hf hr (by positivity)
  have h₁ := hh.trans (h.loss (P := R/κ) hk (by linarith only [hC.nn,hp])).2
  have h₂ := hs.complex hν hy hf ht
  rw [show 19*κ = κ+18*κ by ring]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Law.E_add]
  refine ν.E_mono fun x _ => ?_
  rw [eval_sub,norm_sub_rev (evalPair C _ _ _ _)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end LogRank.ScaleWeight
