module
public import LogRank.TangentChoice.CutSpec

/-!
# Local scales for the spectral cuts
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

structure Frame where
  m : ℕ
  j : ℕ
  p : ℕ
  L : ℕ
  Lr : ℕ
  S : ℝ
  k : ℝ
  C : ℝ
  r : ℝ
  F : ℝ
  d : ℝ
  hm : 1 ≤ m
  hm' : (m:ℝ)+1 ≤ S
  hp : 2 ≤ p
  hj : 1 ≤ j
  hj' : j ≤ 2*p
  hC : 1 ≤ C
  hC' : C ≤ F
  hr : 1 ≤ r
  hr' : r ≤ F
  hp' : (p:ℝ) ≤ F
  hF : 10^20 ≤ F
  hF' : F^100 ≤ log S
  hS : 1000 ≤ S
  hk : 2 ≤ k
  hk' : (log S)^(100*(L+Lr+1)) ≤ log k
  hd : 1 ≤ d
  hd' : log d ≤ S
  dim : d ≤ k^r

namespace Frame
variable (a : Frame)

def T := log a.S
def D := 16*(2*a.p+1)*a.r
def P := a.S^a.p
def X := a.P^(10000*exponent a.D)
def δ := 1/a.P^1000
def q := a.k^(1/100000:ℝ)
def b := a.X^5/a.d^a.j
def c := a.d/(a.X^5*a.d^a.j)
def t := a.X^10/a.d
def rows := a.d^a.j*a.P^2/a.d
def w := ⌈a.S^3⌉₊

lemma k1 : 1 ≤ a.k := by linarith only [a.hk]
lemma k0 : 0 < a.k := zero_lt_one.trans_le a.k1
lemma d0 : 0 < a.d := zero_lt_one.trans_le a.hd
lemma S1 : 1 ≤ a.S := by linarith only [a.hS]
lemma S0 : 0 < a.S := zero_lt_one.trans_le a.S1
lemma F1 : 1 ≤ a.F := by linarith only [a.hF]
lemma F0 : 0 < a.F := zero_lt_one.trans_le a.F1
lemma FT : a.F ≤ a.T := (le_self_pow₀ a.F1 (by decide : 100 ≠ 0)).trans a.hF'
lemma T1 : 1 ≤ a.T := a.F1.trans a.FT
lemma T0 : 0 < a.T := a.F0.trans_le a.FT
lemma Tbig : 10^20 ≤ a.T := a.hF.trans a.FT
lemma p2 : (2:ℝ) ≤ a.p := by exact_mod_cast a.hp
lemma j1 : (1:ℝ) ≤ a.j := by exact_mod_cast a.hj
lemma j2 : (a.j:ℝ) ≤ 2*a.p := by exact_mod_cast a.hj'

lemma d_order : a.r*(a.j+1) ≤ (1/16:ℝ)*a.D := by
  rw [D,show 1/16*(16*(2*(a.p:ℝ)+1)*a.r) = a.r*(2*a.p+1) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [a.j2]) (zero_le_one.trans a.hr)

lemma d_raw : a.r ≤ (1/16:ℝ)*a.D :=
  (le_mul_of_one_le_right (zero_le_one.trans a.hr) (by simp)).trans a.d_order

lemma D1 : 1 ≤ a.D := by linarith only [a.hr,a.d_raw]
lemma D0 : 0 < a.D := zero_lt_one.trans_le a.D1

lemma D_up : a.D ≤ a.F^3 := by
  have h₁ : 16*(2*(a.p:ℝ)+1) ≤ a.F^2 := by
    nlinarith only [a.hp',a.hF,mul_le_mul_of_nonneg_right (show 50 ≤ a.F by
      linarith only [a.hF]) a.F0.le]
  rw [D,pow_succ]
  exact mul_le_mul h₁ a.hr' (zero_le_one.trans a.hr) (sq_nonneg _)

lemma D_plus : a.D+1 ≤ a.F^4 := by
  rw [pow_succ]
  linarith only [a.D_up,one_le_pow₀ (n:=3) a.F1,
    mul_le_mul_of_nonneg_right (show 2 ≤ a.F by linarith only [a.hF]) (pow_nonneg a.F0.le 3)]

lemma exp1 : 1 ≤ exponent a.D := by
  unfold exponent
  exact one_le_pow₀ (by linarith only [a.D1])

lemma exp0 : 0 < exponent a.D := zero_lt_one.trans_le a.exp1

lemma exp_up : exponent a.D ≤ a.T := by
  refine le_trans ?_ ((pow_le_pow_right₀ a.F1 (by decide : 5*6 ≤ 100)).trans a.hF')
  rw [pow_mul]
  unfold exponent
  refine pow_le_pow_left₀ (by have := a.D1; positivity) ?_ _
  rw [pow_succ' a.F 4]
  exact mul_le_mul (by linarith only [a.hF]) a.D_plus (by linarith only [a.D1]) a.F0.le

lemma D_up_T : a.D ≤ a.T :=
  a.D_up.trans ((pow_le_pow_right₀ a.F1 (by decide : 3 ≤ 100)).trans a.hF')

lemma j_up_T : (a.j:ℝ) ≤ a.T := by
  refine le_trans ?_ ((pow_le_pow_right₀ a.F1 (by decide : 2 ≤ 100)).trans a.hF')
  nlinarith only [a.j2,a.hp',mul_le_mul_of_nonneg_right
    (show 2 ≤ a.F by linarith only [a.hF]) a.F0.le]

lemma k_pow {n : ℕ} (hn : n ≤ 100*(a.L+a.Lr+1)) : a.T^n ≤ log a.k :=
  (pow_le_pow_right₀ a.T1 hn).trans a.hk'

lemma Tk : a.T ≤ log a.k := (le_self_pow₀ a.T1 (by decide : 2 ≠ 0)).trans (a.k_pow (by omega))
lemma large : 384 ≤ log a.k := by linarith only [a.Tbig,a.Tk]

end Frame
end LogRank.TangentArity.Cut

