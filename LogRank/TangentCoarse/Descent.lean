module
public import LogRank.TangentCoarse.Dimension

/-!
# Lifting a terminal certificate through one search level
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m d i k r : ℕ} {a : ℝ}
  {X U V Y Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  {μ τ ρ : Law X} {u : Signal τ U} {y : X → Y → ℝ} {z : X → Z → ℝ}
  {D : Matrix U Y ℝ}

namespace Plan

/-- A solution still awaiting simultaneous preparation on its terminal law. -/
def Reaches (p : Plan t) (μ : Law X) (y : X → Y → ℝ) (a : ℝ) (m r : ℕ) : Prop :=
  ∃ (ν : Law X) (V : Type) (_ : Fintype V) (v : Signal ν V)
    (m' : ℕ) (a' : ℝ) (d : ℕ) (c : Chain X V Y),
    d ≤ r ∧ m ≤ m' ∧ (m':ℝ) ≤ p.cap ∧ a-12*(d:ℝ)*p.σ ≤ a' ∧ a' ≤ a ∧
    Shift μ ν (p.K^(a-p.σ)/2) ∧ Ready v p.K p.D p.σ a' (p.Q m') ∧
    LowGap v m' ∧ c.Valid p v y m' d

/-- The current field is close to a fixed linear image of the preceding target. -/
structure Bin (p : Plan t) (μ : Law X) (y : X → Y → ℝ) (a : ℝ)
    (u : Signal τ U) (D : Matrix U Y ℝ) : Prop where
  shift : Shift μ τ 1
  input : Input u p.K p.D p.σ a
  dim : Fintype.card U ≤ Fintype.card Y
  op : Op D p.normalizer
  close : Bdd τ (u.v - fun x => D *ᵥ y x) (tiny p.K p.σ^18)

lemma Costs.bin (q : p.Costs) (hy : Target μ y p.K p.D p.δ a)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) :
    ∃ (τ : Law X) (U : Type) (_ : Fintype U) (u : Signal τ U)
      (D : Matrix U Y ℝ), p.Bin μ y a u D := by
  obtain ⟨τ,U,hU,u,A,w,hτ,hu,hd,hA,hw,_,he⟩ :=
    hy.flatten q.terminal.slack p.hd p.hδ ha ha' q.scale
  have hp := lowerScale_pos p.hk p.hd p.hδ
  have hw' := hp.trans_le hw
  refine ⟨τ,U,hU,u,w⁻¹ • A,hτ,hu,hd,?_,?_⟩
  · refine (hA.scale (inv_nonneg.mpr hw'.le)).mono ?_
    rw [mul_one,normalizer]
    exact le_trans (by simpa only [one_div] using one_div_le_one_div_of_le hp hw :
      w⁻¹ ≤ (lowerScale p.K p.D p.δ)⁻¹) (le_add_of_nonneg_left (by norm_num))
  · intro x hx
    rw [Pi.sub_apply,smul_mulVec]
    exact he x hx

lemma Costs.stop (q : p.Costs) (ha : 0.09 ≤ a) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    (hb : p.Bin μ y a u D) (ht : p.Terminal a m u) : p.Reaches μ y a m r := by
  obtain ⟨ν,V,hV,v,A,hν,hv,hg,hA,he⟩ := ht
  have hk := q.terminal.slack
  have hsize : 0 < Fintype.card V :=
    Nat.cast_pos.mp ((rpow_pos_of_pos p.k0 _).trans_le hv.lower)
  refine ⟨ν,V,hV,v,m,a,0,Chain.last u.v v.v A D,Nat.zero_le _,le_rfl,hm',
    by simp,le_rfl,hb.shift.step hν ?_,hv,hg,
    Chain.final_step q hm hm' hsize hv.dim hA hb.op he (hb.close.shift hν)⟩
  have hcost := hk.pay (by linarith only [hk.lle] : 4*tiny p.K p.σ ≤ 1)
    (by linarith : a-2*p.σ+p.σ ≤ a-p.σ)
  linarith only [hcost,one_le_rpow p.k1 (by linarith only [ha,hk.le] : 0 ≤ a-2*p.σ)]

lemma Costs.return_step (q : p.Costs) (ha : 0.09 ≤ a) (hm : p.m₀ ≤ m)
    (hr : r+1 ≤ levels p.D) (hb : p.Bin μ y a u D)
    (hρ : Shift τ ρ (p.K^(a-2*p.σ)))
    {j : Index p.J} {R : Route X U Z}
    (hR : R.Valid ρ u.v z p.K p.D p.penalty₀ p.R ((p.J:ℝ)*p.coeff m j) p.β)
    (hn : p.Reaches ρ z (a-12*p.σ) (advance t.A m j.val.val) r) :
    p.Reaches μ y a m (r+1) := by
  obtain ⟨ν,V,hV,v,m',a',d,c,hd,hmm,hm',ha₁,ha₂,hν,hv,hg,hc⟩ := hn
  have hm₀ := p.hm.trans hm
  have hl := (advance_ge (A := t.A) hm₀ j.property).trans hmm
  have hd' := Nat.succ_le_succ hd
  have hh : 0 ≤ (p.J:ℝ)*p.coeff m j :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (p.coeff_ge hm₀ _))
  have hk := q.terminal.slack
  refine ⟨ν,V,hV,v,m',a',d+1,c.pull R D,hd',hl,hm',?_,?_,
    (hb.shift.trans hρ).step hν ?_,hv,hg,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [ha₁]
  · linarith only [ha₂,p.hσ]
  · have hcost := hk.pay (by linarith only [hk.lle] : 6*tiny p.K p.σ ≤ 1)
      (by linarith : a-2*p.σ+p.σ ≤ a-p.σ)
    have hu := one_le_rpow p.k1 (by linarith only [ha,hk.le] : 0 ≤ a-2*p.σ)
    have hv := rpow_le_rpow_of_exponent_le p.k1
      (by linarith only [p.hσ] : a-12*p.σ-p.σ ≤ a-2*p.σ)
    linarith only [hcost,hu,hv]
  · exact hc.pull_step q (hm.trans hl) hm' (hd'.trans hr) hν.change.ac hv.dim
      hb.input.dim hb.op (hb.close.shift (hρ.trans hν)) hR hh (p.coefficient_future hm₀ j hmm)

end Plan
end LogRank.TangentCoarse

