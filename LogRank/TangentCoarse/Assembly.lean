module
public import LogRank.TangentCoarse.Trial

/-!
# Simultaneous admissibility and the final scalar restriction
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m B H d : ℕ} {a α : ℝ}
  {X V Y : Type} [Fintype X] [Fintype V] [Fintype Y]
  {μ ν ρ : Law X} {v : Signal μ V} {y : X → Y → ℝ} {c : Chain X V Y}

namespace Plan

lemma Checks.prepare (q : p.Checks B H)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hd : d ≤ levels p.D)
    (hc : c.Valid p v y m d) :
    ∃ ρ : Law X, Shift μ ρ (p.K^(a-10*p.σ)) ∧ c.probes.All (Probe.Ready ρ p.T p.β) := by
  have hV : 0 < Fintype.card V :=
    Nat.cast_pos.mp ((rpow_pos_of_pos p.k0 _).trans_le hv.lower)
  have hv' := hv.dim.trans (rpow_le_rpow_of_exponent_le p.k1
    (by linarith only [p.hd] : p.D ≤ 5*p.D))
  have ht : c.probes.count ≤ p.M := by
    unfold M
    linarith only [p.measure_ge (levels p.D),hc.count',(Nat.cast_le (α := ℝ)).mpr hd]
  have hs := q.path.cost.terminal.slack.le
  have hp := p.hσ
  obtain ⟨ρ,hρ,hprobe⟩ := t.prepare (fun i => (c.probes.get i).z)
    (μ := μ) (α := a-11*p.σ) p.hk p.d1 p.M_two p.β_pos q.β_le
    (by linarith) (by linarith) p.hσ (by linarith) q.prep hV hv' ht
    (fun i => (hc.probes i).2) (fun i => (hc.probes i).1.mono (p.measure_le hd))
  rw [show a-11*p.σ+p.σ = a-10*p.σ by ring] at hρ
  exact ⟨ρ,hρ,hprobe⟩

lemma Checks.normalize (q : p.Checks B H) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hd : d ≤ levels p.D)
    (hc : c.Valid p v y m d) (hY : (Fintype.card Y:ℝ) ≤ p.K^p.D) :
    ∃ ν : Law X, Shift μ ν (p.K^(a-9*p.σ)/4) ∧ c.probes.All (Probe.Ready ν p.T p.β) ∧
      Bdd ν (p.top⁻¹ • c.z) 1 ∧ Scalar ν p.K (a-14*p.σ) (p.top⁻¹ • c.z) := by
  obtain ⟨ρ,hρ,ht⟩ := q.prepare ha ha' hv hd hc
  have hk := q.path.cost.terminal.slack
  have hs := hk.le
  have hp := p.hσ
  have hn : Bdd ρ (p.top⁻¹ • c.z) 1 := by
    have htop := zero_lt_one.trans_le p.top_one
    refine (((hc.bdd.mono (p.amp_le hd)).shift hρ).smul p.top⁻¹).mono ?_
    rw [abs_of_pos (inv_pos.mpr htop),inv_mul_cancel₀ htop.ne']
  have hdim : (Fintype.card (V × Y):ℝ) ≤ p.K^(2*p.D) := by
    rw [Fintype.card_prod,Nat.cast_mul,two_mul,rpow_add p.k0]
    exact mul_le_mul hv.dim hY (Nat.cast_nonneg _) (rpow_nonneg p.k0.le _)
  obtain ⟨ν,hν,hz⟩ := reg_one t.reg p.hk (by linarith only [p.hd] : 1 ≤ 2*p.D)
    (by linarith : 0 < a-14*p.σ) (by linarith : a-14*p.σ < a-13*p.σ)
    (by linarith) (by ring) q.scalar hdim hn
  refine ⟨ν,hρ.step hν ?_,ht.imp (fun _ h => h.restrict hν.change.ac),hn.shift hν,hz⟩
  have hh := hk.pay (by linarith only [hk.lle] : 8*tiny p.K p.σ ≤ 1)
    (by linarith : a-10*p.σ+p.σ ≤ a-9*p.σ)
  have hl := rpow_le_rpow_of_exponent_le p.k1 (by linarith : a-13*p.σ ≤ a-10*p.σ)
  linarith only [hh,hl]

theorem Checks.solve (q : p.Checks B H) (ha : 0.11 ≤ α) (ha' : α ≤ 0.20)
    (hy : Target ν y p.K p.D p.δ α) :
    ∃ (ρ : Law X) (a : ℝ) (V : Type) (_ : Fintype V) (m : ℕ) (Z : X → V × Y → ℝ),
      Change ν ρ (p.K^(α-p.σ)) ∧ Test ρ y Z p.K p.D α p.δ p.σ a t.C p.m₀ m t.L B H := by
  obtain ⟨μ,V,hV,v,m,a,d,c,hd,hm,hm',hl,hu,hμ,hv,hg,hc⟩ := q.path.path ha ha' hy
  have ha₁ := p.room hd (by linarith only [ha,hl] : 0.11-12*(d:ℝ)*p.σ ≤ a)
  have ha₂ := hu.trans ha'
  obtain ⟨ρ,hρ,ht,hb,hs⟩ := q.normalize ha₁ ha₂ hv hd hc hy.dim
  refine ⟨ρ,a,V,hV,m,p.top⁻¹ • c.z,(hμ.step hρ ?_).change,?_,hu,hv.lower,hv.dim,
    hm,hm'.trans q.cap_bound,hb,hs,q.trial ha₁ ha₂ hm hm' hv hg hd hc hρ ht
      (hy.bounded.shift hμ) hy.dim⟩
  · have hh := rpow_le_rpow_of_exponent_le p.k1 (by linarith only [hu,p.hσ] :
      a-9*p.σ ≤ α-p.σ)
    linarith only [hh,rpow_nonneg p.k0.le (α-p.σ)]
  · linarith only [hl,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) p.hσ.le]

end Plan

/-- Separate all scale choices from the analytic proof. -/
def Calibrated (t : Tools) (B H : ℕ) : Prop :=
  ∀ p : Plan t, size p.K p.D p.δ ^ H ≤ log p.m₀ →
    (size p.K p.D p.δ + log p.m₀ + 1/p.σ)^H ≤ log p.K → p.Checks B H

theorem search_of_calibrated (h : Calibrated t B H) : Search t.C t.L B H := by
  intro X Y hX hY μ y K D α δ σ m₀ hk hd ha ha' he he' hs hs' hm hl hu hY hb hc hmixed hv
  let p : Plan t := ⟨K,D,σ,δ,m₀,hk,hd,hs,hs',he,he',hm⟩
  refine (h p hl hu).solve ha ha' ⟨hY,hb,hc,hmixed,?_⟩
  exact le_trans (by change (δ/10)^2 ≤ δ^2; nlinarith only [sq_nonneg δ]) hv

end LogRank.TangentCoarse

