module
public import LogRank.TangentOptimize.Stationary

/-! Certificates for exact tests at a stationary point, uniform on all later supports. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


lemma twice_lower {D R : ℝ} (hr : 100 ≤ R) (hd : 1 ≤ D) : 2 ≤ mapCost D R :=
  le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith))) (twice_cube hr hd)

lemma program_size {K D v : ℝ} (hk : 2 ≤ K) (hd : 1 ≤ D) (hv : v ≤ K^(4*D)) :
    v+2 ≤ K^(5*D) := by
  have hp : 0 < K := by linarith
  have h (x : ℝ) (hx : 1 ≤ x) : 2 ≤ K^x := by
    simpa only [Real.rpow_one] using
      le_trans (show 2 ≤ K^(1:ℝ) by rwa [Real.rpow_one])
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hx)
  rw [show 5*D = 4*D + D by ring,Real.rpow_add hp]
  nlinarith only [hv,h D hd,h (4*D) (by linarith)]


namespace Point.Good
variable {K D H R A β : ℝ} {g : Point X Y Z V}
  {u : X → Y → ℝ} {y : X → Z → ℝ} (p : g.Good μ u y K D H R A β)
include p


lemma models :
    Models μ g.J K (mapCost D R) ∧
      Models μ (fun z => solve H g.T (g.J z)) K (mapCost D R) := by
  obtain ⟨s,W,c,hw,hc,hx,he⟩ := unit_program (zero_lt_one.trans_le p.oneH) p.normX
  have hs : (Fintype.card (Option (Option V)) : ℝ) ≤ K^(5*D) := by
    rw [Fintype.card_option,Fintype.card_option,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      add_assoc,one_add_one_eq_two]
    exact program_size p.base p.dim p.dimV
  let B := jacProgram g.Q g.F W c
  have hb : Op B (R^3) :=
    jacProgram_op (p.normQ.mono p.hA) p.normF hw hc p.low p.hH
  have hh (z : X) (_ : 0 < μ z) (v : V → ℝ) :
      B *ᵥ prodVec v (s.v z) = g.J z *ᵥ v := by
    rw [show B = jacProgram g.Q g.F W c from rfl,jacProgram_apply _ _ _ (he z),hx]
    rfl
  refine ⟨?_,model_solve p.base p.dim p.low p.oneH p.hH p.normT hs hb hh⟩
  have h₁ : 1 ≤ K := by linarith only [p.base]
  have h₂ : 2 ≤ mapCost D R := twice_lower p.low p.dim
  have h : Realizes μ g.J K (4*R^3) (5*D) := by
    refine ⟨_,_,s,appendVec c * B,hs,((append_op Y c).mono hc).comp hb,fun z hz => ?_⟩
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [evaluate_apply,← mulVec_mulVec,hh z hz,appendVec_mul,contract_append]
    exact ((append_dual (V := Y) (s.v z) c _).trans (by
      rw [dotProduct_comm,he z,one_smul])).symm
  apply Realizes.models _ h₁ h₂
  have hr := p.low
  have hd := p.dim
  have hn : 2 ≤ 2+D+R := by linarith
  have h4 := PowerLimit.basic hn (by norm_num : (0:ℝ) ≤ 4) (by linarith)
  have h5 := PowerLimit.basic hn (by norm_num : (0:ℝ) ≤ 5) (by linarith)
  have hR := PowerLimit.basic hn (by linarith : 0 ≤ R) (by linarith)
  have hD := PowerLimit.basic hn (by linarith : 0 ≤ D) (by linarith)
  exact h.mono h₁ (((h4.mul (hR.pow 3)).inc (by decide : 1+1*3 ≤ 32)).le)
    (((h5.mul hD).inc (by decide : 1+1 ≤ 32)).le)

end Point.Good

namespace Point.Good
variable {K D H R A β : ℝ} {g : Point X Y Z V}
  {u : X → Y → ℝ} {y : X → Z → ℝ} (p : g.Good μ u y K D H R A β)
include p


lemma cert_aux {ν : Law X} {z : X → U × Z → ℝ} {M : ℝ} (hν : ν.AC μ)
    (hz : Certificate ν z K M) :
    Certificate ν (move (g.output H).aux z) K (stepCost D R * M) := by
  have hh := (p.models.2.restrict hν).transport hz
  have hl := twice_lower p.low p.dim
  have h : 4*mapCost D R ≤ stepCost D R :=
    (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 4*mapCost D R)).trans
      (stepCost_bound p.low p.dim)
  exact hh.mono (mul_le_mul_of_nonneg_right h (by linarith only [hz.2.1]))

lemma cert_old {ν : Law X} {z : X → U × Z → ℝ} {M : ℝ} (hν : ν.AC μ)
    (hz : Certificate ν z K M) :
    Certificate ν (move (g.output H).old z) K (stepCost D R * M) := by
  have hh := (p.models.1.restrict hν).transport ((p.models.2.restrict hν).transport hz)
  have he : move (g.output H).old z =
      move g.J (move (fun i => solve H g.T (g.J i)) z) := by
    ext x i
    exact congrFun (congrFun
      (lift_move (g.J x) (fun v => solve H g.T (g.J v)) z).symm x) i
  rw [he]
  refine hh.mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (stepCost_bound p.low p.dim) (by linarith only [hz.2.1])

end Point.Good

end LogRank.TangentOptimize
