module
public import LogRank.ScaleModel.ChannelLimit

/-! Dimension estimates for individual channels and products of channels. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {I U V Z : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype V] [Fintype Z]
  {D : ℝ} {i j n : ℕ}

lemma PowerLimit.prodCard (h : PowerLimit D i (Fintype.card U:ℝ))
    (g : PowerLimit D j (Fintype.card V:ℝ)) :
    PowerLimit D (i+j) (Fintype.card (U × V):ℝ) := by
  rw [Fintype.card_prod,Nat.cast_mul]
  exact h.mul g

lemma PowerLimit.realCard (h : PowerLimit D i (Fintype.card U:ℝ)) :
    PowerLimit D (i+1) (Fintype.card (RealSpace U):ℝ) := by
  unfold RealSpace
  rw [Fintype.card_sum,Nat.cast_add]
  simpa only [max_self] using h.add h

lemma PowerLimit.wordCard (h : PowerLimit D i (Fintype.card U:ℝ)) (p : ℕ) :
    PowerLimit D (i*p) (Fintype.card (Word U p):ℝ) := by
  unfold Word
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact h.pow p

lemma PowerLimit.functionCard (h : PowerLimit D i (Fintype.card U:ℝ)) :
    PowerLimit D (i*Fintype.card I) (Fintype.card (I → U):ℝ) := by
  rw [Fintype.card_fun,Nat.cast_pow]
  exact h.pow _

lemma PowerLimit.piCard {U : I → Type} [∀ i, Fintype (U i)] (hD : 2 ≤ D)
    (h : ∀ j, PowerLimit D i (Fintype.card (U j):ℝ)) :
    PowerLimit D (i*Fintype.card I) (Fintype.card (∀ j, U j):ℝ) := by
  refine ⟨hD,by positivity,?_⟩
  rw [Fintype.card_pi,Nat.cast_prod,pow_mul]
  simpa only [prod_const,card_univ] using prod_le_prod₀ (s := univ)
    (fun j _ => (h j).nn) (fun j _ => (h j).le)

namespace ReplaceData
variable {b : ReplaceData}

structure Fits (b : ReplaceData) (T : Channel Z b.p) : Prop where
  low : (Fintype.card T.U:ℝ) ≤ b.d
  high : (Fintype.card T.H:ℝ) ≤ b.h
  last : (Fintype.card T.J:ℝ) ≤ b.e
  side : LastSize T.H T.J b.t (4*max b.e b.t)
  raw : Op (canonical T.coeff) (b.P*b.S^b.p)

namespace Checks
variable {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
include h

lemma width_sum : b.d+b.e+b.h+b.z+1 ≤ b.width := by
  exact le_mul_of_one_le_left (by linarith only [h.hd,h.he,h.hh,h.hz]) (by linarith)

lemma widthTwo : 2 ≤ b.width :=
  (show 2 ≤ b.d+b.e+b.h+b.z+1 by linarith only [h.hd,h.he,h.hh,h.hz]).trans h.width_sum

lemma width_sum_limit : PowerLimit b.width 1 (b.d+b.e+b.h+b.z+1) :=
  PowerLimit.basic h.widthTwo (by linarith only [h.hd,h.he,h.hh,h.hz]) h.width_sum

lemma width_d (hu : (Fintype.card U:ℝ) ≤ b.d) :
    PowerLimit b.width 1 (Fintype.card U:ℝ) :=
  h.width_sum_limit.mono (by positivity) (by linarith only [hu,h.he,h.hh,h.hz])

lemma width_e (hu : (Fintype.card U:ℝ) ≤ b.e) :
    PowerLimit b.width 1 (Fintype.card U:ℝ) :=
  h.width_sum_limit.mono (by positivity) (by linarith only [hu,h.hd,h.hh,h.hz])

lemma width_h (hu : (Fintype.card U:ℝ) ≤ b.h) :
    PowerLimit b.width 1 (Fintype.card U:ℝ) :=
  h.width_sum_limit.mono (by positivity) (by linarith only [hu,h.hd,h.he,h.hz])

lemma width_z (hu : (Fintype.card U:ℝ) ≤ b.z) :
    PowerLimit b.width 1 (Fintype.card U:ℝ) :=
  h.width_sum_limit.mono (by positivity) (by linarith only [hu,h.hd,h.he,h.hh])

lemma width_le {x : ℝ} (hx : PowerLimit b.width i x) (hi : i ≤ 100*(b.m+b.p+2)) :
    x ≤ b.s.K^b.s.D := hx.end_le (hi.trans (bigQ b)) h.hdim

lemma width_low {T : Channel Z b.p} (hf : b.Fits T) :
    PowerLimit b.width (b.p+1) (Fintype.card T.Low:ℝ) := by
  simpa only [one_mul] using
    ((h.width_d hf.low).wordCard b.p).prodCard (h.width_e hf.last)

lemma width_pair {T : Channel Z b.p} (hf : b.Fits T) :
    (Fintype.card (RealSpace T.Low):ℝ)+1 ≤ b.s.K^b.s.D :=
  h.width_le ((h.width_low hf).realCard.add (PowerLimit.one h.widthTwo)) (by omega)

lemma width_value (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    (Fintype.card (RealSpace Z):ℝ)+1 ≤ b.s.K^b.s.D :=
  h.width_le ((h.width_z hz).realCard.add (PowerLimit.one h.widthTwo)) (by omega)

lemma width_product (hi : Fintype.card I ≤ b.m) (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    (Fintype.card (I → RealSpace Z):ℝ) ≤ b.s.K^b.s.D :=
  h.width_le ((h.width_z hz).realCard.functionCard (I := I)) (by omega)

lemma width_channels {T : I → Channel Z b.p} (hi : Fintype.card I ≤ b.m)
    (hf : ∀ i, b.Fits (T i)) :
    (Fintype.card ((∀ i, (T i).H) × (∀ i, (T i).Low)):ℝ) ≤ b.s.K^b.s.D := by
  apply (PowerLimit.piCard h.widthTwo (fun i => h.width_h (hf i).high) |>.prodCard
    (PowerLimit.piCard h.widthTwo (fun i => h.width_low (hf i)))).end_le _ h.hdim
  rw [Q]
  have hm : Fintype.card I ≤ b.m+b.p+2 := by omega
  have hp : b.p+1 ≤ b.m+b.p+2 := by omega
  have ht := Nat.mul_le_mul hp hm
  have ht' := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (b.m+b.p+2)
  have ht'' := Nat.pow_le_pow_right (by omega : 0 < b.m+b.p+2) (by decide : 2 ≤ 3)
  rw [sq] at ht' ht''
  omega

lemma fits_raw {T : Channel Z b.p} (hf : b.Fits T) :
    Op (canonical T.coeff) b.raw := by
  have hp := h.hP
  have hs := h.hS
  refine hf.raw.mono ?_
  unfold raw
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans h.hP) b.s.hm) (by positivity)

end Checks
end ReplaceData
end LogRank.ScaleModel
