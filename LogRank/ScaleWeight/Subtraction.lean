module
public import LogRank.ScaleWeight.Comparison

/-! Approximating one pairing and controlling the corresponding residual on one cut. -/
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

variable {Q P : ℝ}

lemma Budget.rate_le (h : Budget K a b B D Q T L) : Q * K^(-(b/1024)) ≤ 1 := by
  have hk : 0 < K := by linarith [h.room.two]
  have hq : 0 < Q := by linarith [h.size]
  rw [rpow_neg hk.le,← div_eq_mul_inv,div_le_one (by positivity)]
  exact (small_ratio h.room hq h.log_le).trans
    (rpow_le_rpow_of_exponent_le (by linarith [h.room.two])
      (by linarith [h.rate,h.room.pos]))

lemma Budget.decay (h : Budget K a b B D Q T L) :
    Q * (2*K^(-b/3)) ≤ 1 := by
  have hk := h.room.two
  have hb : 0 < b := by linarith [h.rate,h.room.pos]
  have he := rpow_le_rpow_of_exponent_le (show 1 ≤ K by linarith)
    (show -b/3 ≤ -(b/2)/3 by linarith)
  rw [mul_comm Q]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    (le_self_pow₀ (by linarith [h.size]) (by decide : (2:ℕ) ≠ 0))
    (by linarith [h.size]) (by positivity)).trans h.mean_error

lemma Budget.loss (h : Budget K a b B D Q T L)
    (hk : 0 < κ) (hp : P^4 ≤ κ*Q) :
    P^4 * (2*K^(-b/3)) ≤ κ ∧ P^4 * K^(-(b/1024)) ≤ κ := by
  have : 0 < K := by linarith [h.room.two]
  constructor
  · refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2*K^(-b/3))).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hk.le h.decay
  · refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ K^(-(b/1024)))).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hk.le h.rate_le

/-- The tests use this cut's own residual. No estimate for the projection of a term
from another cut is needed. Only the pair on the first side needs mixed tails. -/
theorem subtract (h : Budget K a b B D Q T L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : Bdd μ w 1) (hz : Bdd μ z 1)
    (hsv : Scalar μ K b v) (hsu : Scalar μ K b u)
    (hm : ScaleTransfer.Mixed μ K b v w)
    (hσ : 0 ≤ σ) (hsp : Spread μ v σ) (hs : (Fintype.card W:ℝ)*σ ≤ T^2)
    (hi : (Fintype.card Z:ℝ) ≤ K^D) (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hC : Op C R) (hp : R + (R/κ)^4 ≤ κ*Q) :
    ∃ (d : Factors W Z V U) (N : Gauge U), d.Cost (R/κ) ∧ Cheap μ u K a b Q N ∧
      |common μ d.matrix v u w z - apart μ C v u w z| ≤ 2*κ ∧
      Controls μ v K b κ N (C-d.matrix) := by
  obtain ⟨d,hcost,he⟩ := approximate hk hk' hC hv hu
  have hs' := (hC.sub (d.op hcost)).mono hp
  obtain ⟨N,hN,hctrl⟩ := controls h g hv hu hsv hsu hσ hsp hs hi hd hk hs' he
  refine ⟨d,N,hcost,hN,?_,hctrl⟩
  have hba : a ≤ b := by linarith [h.rate,h.room.pos]
  have hl := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 192)
    h.room.pos hba).trans (log_margin h.room)
  have h₁ := (compare_factors h.room.two (h.room.pos.trans_le hba) hl hv hu hw hz hm hcost).trans
    (h.loss (P := R/κ) hk (by linarith only [hp,hC.nn])).1
  have h₂ := apart_residual he hw hz
  rw [abs_sub_comm] at h₂
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end LogRank.ScaleWeight
