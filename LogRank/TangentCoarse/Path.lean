module
public import LogRank.TangentCoarse.Descent

/-!
# Finitely many successive optimizer choices
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m i k r : ℕ} {a : ℝ}
  {X U Y : Type} [Fintype X] [Fintype U] [Fintype Y]
  {μ τ : Law X} {u : Signal τ U} {y : X → Y → ℝ} {D : Matrix U Y ℝ}

namespace Plan

def Reachable (p : Plan t) (X : Type) [Fintype X] (r : ℕ) : Prop :=
  ∀ {Y : Type} [Fintype Y] {μ : Law X} {y : X → Y → ℝ} {a : ℝ} {i k : ℕ},
    i+r = TangentCoarse.levels p.D → 2^i ≤ k → 0.11-12*(i:ℝ)*p.σ ≤ a → a ≤ 0.20 →
    Target μ y p.K p.D p.δ a → (Fintype.card Y:ℝ) ≤ p.K^(p.budget k) →
    p.Reaches μ y a (p.degree k) r

lemma Bin.realizable (hb : p.Bin μ y a u D)
    (hd : (Fintype.card Y:ℝ) ≤ p.K^(p.budget k)) (hk : 1 ≤ k) : (k:ℝ) ≤ ratio p.D :=
  realized hk (hb.input.lower.trans ((Nat.cast_le.mpr hb.dim).trans hd))

set_option maxHeartbeats 650000 in
theorem PathChecks.reachable (q : p.PathChecks) (X : Type) [Fintype X] (r : ℕ) :
    p.Reachable X r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro Y hY μ y a i k hi hk ha ha' hy hd
    have hi' : i ≤ TangentCoarse.levels p.D := by omega
    have ha₀ := p.room hi' ha
    have hk₁ : 1 ≤ k := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans hk
    obtain ⟨τ,U,hU,u,D,hb⟩ := q.cost.bin hy ha₀ ha'
    have hsize := hb.realizable hd hk₁
    have hl := q.levels k hk₁ hsize
    have hm := p.degree_ge hk₁
    rcases hl.loop.finish hb.input ha₀ ha' with ht|hf
    · exact q.cost.stop ha₀ hm (p.degree_bound hsize) hb ht
    obtain ⟨ρ,j,Z,hZ,z,R,hρ,hz,hd',hR⟩ := hl.smaller hb.input ha₀ ha' hf
    cases r with
    | zero =>
      rw [Nat.add_zero] at hi
      have hh : (2:ℝ)^TangentCoarse.levels p.D ≤ (k:ℝ) := by rw [← hi]; exact_mod_cast hk
      exact ((ratio_lt_levels p.hd).not_ge (hh.trans hsize)).elim
    | succ r =>
      have hi'' : (i+1)+r = TangentCoarse.levels p.D := by omega
      have hk' : 2^(i+1) ≤ k*j.val.val := by
        rw [pow_succ]
        exact Nat.mul_le_mul hk j.property
      have ha₁ : 0.11-12*((i+1:ℕ):ℝ)*p.σ ≤ a-12*p.σ := by
        rw [Nat.cast_add,Nat.cast_one]
        linarith only [ha]
      have ha₂ : a-12*p.σ ≤ 0.20 := by linarith only [ha',p.hσ]
      have hdim := hd'.trans
        (shrink hl (Nat.cast_nonneg _) ((Nat.cast_le.mpr hb.dim).trans hd) j)
      have hh := ih r (Nat.lt_succ_self r) hi'' hk' ha₁ ha₂ hz hdim
      rw [degree_step] at hh
      exact q.cost.return_step ha₀ hm (by omega : r+1 ≤ TangentCoarse.levels p.D) hb hρ hR hh

theorem PathChecks.path (q : p.PathChecks)
    (ha : 0.11 ≤ a) (ha' : a ≤ 0.20) (hy : Target μ y p.K p.D p.δ a) :
    p.Reaches μ y a p.m₀ (TangentCoarse.levels p.D) := by
  have hd := hy.dim.trans (rpow_le_rpow_of_exponent_le p.k1
    (by norm_num [budget] : p.D ≤ p.budget 1))
  have hh := q.reachable X (TangentCoarse.levels p.D) (zero_add _) (by norm_num : (2:ℕ)^0 ≤ 1)
    (by simpa using ha) ha' hy hd
  simpa only [degree,one_pow,pow_one] using hh

end Plan
end LogRank.TangentCoarse

