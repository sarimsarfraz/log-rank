module
public import LogRank.TangentQuantum.Transport
public import LogRank.ScaleModel.PowerLimit

/-! Polynomial accounting for the program comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


structure Setting (K D e : ℝ) (m : ℕ) (T δ : ℝ) : Prop where
  base : 2 ≤ K
  dim : 1 ≤ D
  rate : 0 < e
  rate1 : e ≤ 1
  copies : 1 ≤ m
  norm : 1 ≤ T
  pos : 0 < δ
  acc : δ ≤ 1

def width (D e : ℝ) := 16 * (D+1) * (1/e)

namespace Setting
variable {K D e T δ : ℝ} {m : ℕ} (p : Setting K D e m T δ)
include p
local notation "N" => size K D e m T δ

lemma m1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr p.copies
lemma mp : (0:ℝ) < m := by linarith [p.m1]
lemma kp : 0 < K := by linarith [p.base]
lemma dp : 0 < D := by linarith [p.dim]
lemma tp : 0 < T := by linarith [p.norm]
lemma inv : 1 ≤ 1/e := (one_le_div p.rate).mpr p.rate1
lemma lK : 0 ≤ log K := log_nonneg (by linarith [p.base])
lemma lT : 0 ≤ log T := log_nonneg p.norm
lemma lm : 0 ≤ log m := log_nonneg p.m1
lemma lδ : 0 ≤ -log δ := neg_nonneg.mpr (log_nonpos p.pos.le p.acc)
lemma llK : 0 ≤ log (2+log K) := log_nonneg (by linarith [p.lK])
omit p in
lemma l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
lemma amount : N = 2+D+1/e + (log 2 + log m + log T - log δ) + log (2+log K) := by
  have hm := p.mp
  have ht := p.tp
  have hd := p.pos
  rw [size, log_div (by positivity) hd.ne', log_mul (by positivity) ht.ne',
    log_mul (by positivity) hm.ne']

lemma parts :
    4 ≤ N ∧ D ≤ N ∧ 1/e ≤ N ∧ log m ≤ N ∧ log T ≤ N ∧ -log δ ≤ N ∧ log 2 ≤ N ∧
    log (2+log K) ≤ N := by
  rw [p.amount]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [p.dim,p.inv,p.lT,p.lm,p.lδ,p.llK,l2]

lemma four : 4 ≤ N := p.parts.1
lemma two : 2 ≤ N := by linarith only [p.four]
lemma one : 1 ≤ N := by linarith only [p.four]
lemma Dbound : PowerLimit N 1 D := PowerLimit.basic p.two p.dp.le p.parts.2.1
lemma eBound : PowerLimit N 1 (1/e) := PowerLimit.basic p.two
  (zero_le_one.trans p.inv) p.parts.2.2.1
lemma mBound : PowerLimit N 1 (log m) := PowerLimit.basic p.two p.lm p.parts.2.2.2.1
lemma TBound : PowerLimit N 1 (log T) := PowerLimit.basic p.two p.lT p.parts.2.2.2.2.1
lemma δBound : PowerLimit N 1 (-log δ) := PowerLimit.basic p.two p.lδ p.parts.2.2.2.2.2.1
lemma log2Bound : PowerLimit N 1 (log 2) :=
  PowerLimit.basic p.two l2 p.parts.2.2.2.2.2.2.1
lemma llBound : PowerLimit N 1 (log (2+log K)) :=
  PowerLimit.basic p.two p.llK p.parts.2.2.2.2.2.2.2

lemma num {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 10^6) : PowerLimit N 10 c :=
  ⟨p.two,hc,hc'.trans ((by norm_num : (10:ℝ)^6 ≤ 4^10).trans
    (pow_le_pow_left₀ (by norm_num) p.four 10))⟩

lemma widthBound : PowerLimit N 13 (width D e) :=
  ((p.num (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul
    (p.Dbound.add (PowerLimit.one p.two))).mul p.eBound

lemma expBound : PowerLimit N 144 (TangentStates.exponent (width D e)) :=
  ((p.num (by norm_num : (0:ℝ) ≤ 10^6) (by norm_num)).mul
    (p.widthBound.add (PowerLimit.one p.two))).pow 6

lemma width1 : 1 ≤ width D e :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [p.dim])) p.inv

lemma width_eq : e/4 * width D e = 4*(D+1) := by
  have he := p.rate
  unfold width
  field_simp
  ring

lemma width_dim : (K^(e/4))^(width D e) = K^(4*(D+1)) := by
  rw [← Real.rpow_mul p.kp.le,p.width_eq]

lemma width_data (hU : (Fintype.card U : ℝ) ≤ K^D) (hY : (Fintype.card Y : ℝ) ≤ K^D) :
    (Fintype.card (Option (U × Y)) : ℝ) ≤ (K^(e/4))^(width D e) := by
  rw [Fintype.card_option, Fintype.card_prod, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, p.width_dim]
  have hk := p.kp
  have hh : 1 ≤ K^D := Real.one_le_rpow (by linarith [p.base]) p.dp.le
  calc
    _ ≤ K^D * K^D + 1 := add_le_add (mul_le_mul hU hY (Nat.cast_nonneg _) (by positivity)) le_rfl
    _ ≤ K^(D+D+1) := by
      rw [Real.rpow_add hk,Real.rpow_one, Real.rpow_add hk]
      nlinarith only [p.base,mul_le_mul_of_nonneg_left p.base (sq_nonneg (K^D)),hh]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [p.base]) (by linarith [p.dim])

lemma width_aux (hS : (Fintype.card S : ℝ) ≤ K^(D*m)) :
    (Fintype.card S : ℝ) ≤ (K^(e/4))^(width D e*m) := by
  rw [← Real.rpow_mul p.kp.le, ← mul_assoc,p.width_eq]
  exact hS.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [p.base])
    (mul_le_mul_of_nonneg_right (by linarith [p.dim]) (Nat.cast_nonneg _)))

end Setting

namespace Setting
variable {K D e T δ τ : ℝ} {m : ℕ} (p : Setting K D e m T δ)
include p
local notation "N" => size K D e m T δ

lemma program (hs : N^256 ≤ log K)
    (hu : 0 < Fintype.card U) (hU : (Fintype.card U : ℝ) ≤ K^D)
    (hY : (Fintype.card Y : ℝ) ≤ K^D)
    (hS : (Fintype.card S : ℝ) ≤ K^(D*m))
    (s : Signal μ S) (f : X → E → ℝ)
    (hf : Bdd μ f 1)
    (h₁ : Scalar μ K e (fun x => prodVec (f x) (s.v x)))
    (h₂ : Mixed μ K e f s.v) : Program U Y s f K e (width D e) m := by
  have hb : 25000/e ≤ log K := by
    rw [div_eq_mul_one_div]
    exact ((p.num (by norm_num) (by norm_num)).mul p.eBound).end_le (by decide) hs
  have he := p.rate
  refine ⟨hu,p.base,he,hb,p.width1,?_,p.copies,?_,p.width_data hU hY,
    p.width_aux hS,hf,h₁,h₂⟩
  · rw [Real.rpow_def_of_pos p.kp]
    exact le_trans (by linarith [(div_le_iff₀ he).mp hb]) (Real.add_one_le_exp _)
  · rw [Real.log_rpow p.kp]
    have hh := (((p.num (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul
      p.expBound).mul p.eBound).end_le (by decide) hs
    rw [← mul_div_assoc, mul_one] at hh
    linarith only [(div_le_iff₀ he).mp hh]

lemma costBound (hτ : 0 < τ) (hτ' : τ ≤ 1) (hh : -log τ ≤ N^40) :
    PowerLimit N 220 (log (cost m (width D e) τ)) := by
  have hm := p.mp
  have ht : PowerLimit N 40 (-log τ) :=
    ⟨p.two,neg_nonneg.mpr (log_nonpos hτ.le hτ'),hh⟩
  have h : log (cost m (width D e) τ) = (4*TangentStates.exponent (width D e)) *
      ((log 2 + log m) + (4 * (-log τ) + (log 2 + log 2))) := by
    rw [cost,price,Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hm.ne', Real.log_div (by positivity) (by positivity),
      Real.log_pow, show Real.log 4 = log 2+log 2 from by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
    push_cast
    ring
  rw [h]
  have h4 := p.num (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  exact ((h4.mul p.expBound).mul ((p.log2Bound.add p.mBound).add
    ((h4.mul ht).add (p.log2Bound.add p.log2Bound)))).inc (by decide)

lemma cost_le (hτ : 0 < τ) (hτ' : τ ≤ 1) (hh : -log τ ≤ N^40) {L : ℕ}
    (hl : 220 ≤ L) : cost m (width D e) τ ≤ exp (N^L) :=
  (Real.log_le_iff_le_exp (cost_pos p.copies hτ)).mp ((p.costBound hτ hτ' hh).inc hl).le

lemma sqrt_cost_le (hτ : 0 < τ) (hτ' : τ ≤ 1) (hh : -log τ ≤ N^40) {L : ℕ}
    (hl : 220 ≤ L) : √(cost m (width D e) τ) ≤ exp (N^L) := by
  have h := p.cost_le hτ hτ' hh hl
  refine Real.sqrt_le_iff.mpr ⟨(exp_pos _).le,h.trans ?_⟩
  rw [sq]
  exact le_mul_of_one_le_right (exp_pos _).le
    (Real.one_le_exp_iff.mpr (pow_nonneg (by linarith [p.two]) _))

end Setting

end LogRank.TangentQuantum
