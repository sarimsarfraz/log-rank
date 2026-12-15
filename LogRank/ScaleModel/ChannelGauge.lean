module
public import LogRank.ScaleModel.BundleTest

/-! Bounds for the two gauges of the extracted product test. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts Channel
namespace ReplaceData
def gaugeCount (b : ReplaceData) := (2^b.p+1)*exp (b.s.K^b.s.a)

namespace Checks
variable {b : ReplaceData} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
  {I Z V U : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype U]
  {T : I → Channel Z b.p}

include h
lemma bigY : 4 ≤ b.largeBase G := (by norm_num : (4:ℝ) ≤ 100).trans (h.bigG.trans h.GY)

lemma YR : b.largeBase G ≤ R :=
  h.Y_le_R (PowerLimit.self (h.twoG.trans h.GY)) (by omega)

lemma coverY : b.s.CoverSize (b.largeBase G) := by
  have hr := h.bigY
  have hd := b.s.hd
  have ha := b.s.ha0
  have ht : 0 ≤ log (2*b.largeBase G) := log_nonneg (by linarith)
  unfold Stage.CoverSize
  refine le_trans ?_ (show (2+b.s.D+1/b.s.a+log (2*R))^b.s.L ≤ log b.s.K from h.cover)
  gcongr
  exact h.YR

lemma gauge {T : Channel Z b.p} (hf : b.Fits T) (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    ∃ N : Gauge T.Low, GaugeSize N (b.largeBase G) b.gaugeCount ∧
      TestsGroup N T.coeff b.P b.S b.B₁ b.s.M := by
  have hU := h.width_d hf.low
  have hH := h.width_h hf.high
  have hJ := h.width_e hf.last
  have hZ := h.width_z hz
  exact group_gauge b.s.cover b.s.hk b.s.hd h.bigY b.s.ha0 b.s.ha h.coverY
    (h.width_le (hU.wordCard b.p) (by omega))
    (fun i hi => h.width_le ((hU.wordCard i).mul (hH.prodCard hJ)) (by omega))
    (fun i hi => h.width_le ((hU.wordCard i).mul hZ) (by omega))
    (h.width_le (h.width_low hf) (by omega)) (h.width_le hH (by omega))
    (h.hm.trans h.hp) h.hP h.hS h.B1 (hf.raw.mono
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans h.hP) h.G1)
        (pow_nonneg (zero_le_one.trans h.hS) _)))

lemma highGauge (hI : Fintype.card I ≤ b.m) (hf : ∀ i, b.Fits (T i))
    (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    ∃ N : ∀ i, Gauge (T i).Low,
      (lowGauge T N).cost R (b.s.K^(10*gaugeRate b.s.α)) ∧
        ∀ i, TestsGroup (N i) (T i).coeff b.P b.S b.B₁ b.s.M := by
  choose N hn hh using fun i => h.gauge (hf i) hz
  have ht := lowGauge_size hn (by linarith only [h.bigY])
  have hr : (b.largeBase G)^Fintype.card I ≤ R :=
    h.Y_le_R ((PowerLimit.self (h.twoG.trans h.GY)).pow _) (by omega)
  have hg : 1 ≤ b.gaugeCount+1 := by unfold gaugeCount; exact le_add_of_nonneg_left (by positivity)
  have hm := pow_le_pow_right₀ hg hI
  exact ⟨N,(ht.mono hr hm).cost h.list,hh⟩

lemma inputGauge (hI : Fintype.card I ≤ b.m)
    (hu : (Fintype.card U:ℝ) ≤ b.s.K^b.s.D)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    {A : Matrix (I → Z) (U × V) ℝ} (ha : Op A R) :
    ∃ N : Gauge U, N.cost R (b.s.K^(10*gaugeRate b.s.α)) ∧
      TestsPencil N A b.inputCap b.s.M := by
  obtain ⟨N,hn,ht⟩ := pencil_gauge b.s.cover b.s.hk b.s.hd h.R4 b.s.ha0 b.s.ha h.cover
    hu (h.width_le (h.width_h hv) (by omega))
    (h.width_le ((h.width_z hz).functionCard (I := I)) (by omega)) ha h.input1
  have hg : 1 ≤ b.gaugeCount+1 := by unfold gaugeCount; exact le_add_of_nonneg_left (by positivity)
  have hh : exp (b.s.K^b.s.a) ≤ b.gaugeCount :=
    le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_left (by positivity))
  have hm := hh.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ hg (by have := h.hm; omega : b.m ≠ 0)))
  exact ⟨N,(hn.mono le_rfl hm).cost h.list,ht⟩

omit h [DecidableEq I] in
lemma slotCount (hI : Fintype.card I ≤ b.m) :
    (Fintype.card (Index I b.p):ℝ) ≤ b.Q := by
  simp only [Index,Fintype.card_sigma,Fintype.card_option,Fintype.card_fin,sum_const,
    card_univ,smul_eq_mul]
  exact_mod_cast (show Fintype.card I*(b.p+1) ≤ b.Q from by
    have h1 := Nat.mul_le_mul (by omega : Fintype.card I ≤ b.m+b.p+2)
      (by omega : b.p+1 ≤ b.m+b.p+2)
    have h2 := Nat.pow_le_pow_right (by omega : 0 < b.m+b.p+2) (by decide : 2 ≤ 3)
    rw [sq] at h2
    unfold Q
    omega)

lemma cutSize {i j : ℝ} (hi : i ≤ b.Q) (hj : j ≤ b.Q) (hi' : 0 ≤ i) (hj' : 0 ≤ j) :
    b.s.CutSize R τ i j := by
  have hh := h.cut
  refine ⟨b.s.hk,b.s.hd,h.R4,b.s.hξ,b.s.hξ',hh.ht,hh.ht',le_trans ?_ hh.large⟩
  have hl : 0 ≤ log (2*R/τ) := log_nonneg
    ((one_le_div h.hτ).mpr (by linarith only [h.R4,hh.ht']))
  have hd := b.s.hd
  have hξ := b.s.hξ
  gcongr

lemma precision_le {i j : ℝ} (hi : i ≤ b.Q) (hj : j ≤ b.Q) :
    100*δ ≤ precision b.s.C b.s.D R b.s.ξ τ i j := by
  have hr := h.R0
  have ht := h.hτ
  have hC := b.s.hc
  have hξ := b.s.hξ
  refine h.prec.trans ?_
  unfold precision
  simp only [neg_mul]
  gcongr

end Checks
end ReplaceData
end LogRank.ScaleModel
