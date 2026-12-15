module
public import LogRank.TangentCoarse.Path

/-!
# Choosing a fresh tangent on an arbitrary trial program
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m B H : ℕ} {a ε : ℝ}
  {X U V Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y]
  {μ ν ρ : Law X} {v : Signal μ V}

namespace Plan

/-- The remaining, purely numerical checks for preparation and trials. -/
structure Checks (p : Plan t) (B H : ℕ) : Prop where
  path : p.PathChecks
  cap_bound : p.cap ≤ (p.m₀:ℝ)^(ratio p.D ^ B)
  name_bound : p.b ≤ (2+p.D)^B
  gain_bound : gain p.K p.D p.δ B * p.top ≤ 0.03
  name_dim : (2+p.names)*tiny p.K p.σ ≤ 1
  name_deg : p.b^1000 ≤ p.m₀
  prep : (prepSize p.K p.D p.M p.β + 1/p.σ)^t.N ≤ log p.K
  scalar : (2 + log 3 + log (2*(2*p.D)) + 1/p.σ)^t.G ≤ log p.K
  prog : ∀ m : ℝ, 1 ≤ m → m ≤ p.cap → programSize p.D m ^ t.G ≤ log p.K
  quantum : ∀ m ε : ℝ, p.m₀ ≤ m → m ≤ p.cap → 0 < ε → ε ≤ 1 →
    let S := work p.K p.D p.δ p.σ m ε ^ H
    exp (-S) ≤ p.β*ε ∧
      (TangentQuantum.size p.K (5*p.D) rate m p.T (p.β*ε) + 1/(p.σ/10^5))^t.L ≤ S

lemma Checks.β_le (q : p.Checks B H) : p.β ≤ 1 :=
  q.path.cost.βle.trans (by norm_num)

lemma Checks.ε_le (q : p.Checks B H) (he : 0 < ε) : p.β*ε ≤ ε :=
  mul_le_of_le_one_left he.le q.β_le

lemma Checks.later (q : p.Checks B H) (ha : 0.09 ≤ a)
    (hρ : Shift μ ρ (p.K^(a-9*p.σ)/2)) (hν : Shift ρ ν (p.K^(2*rate))) :
    Shift μ ν (p.K^(a-9*p.σ)) := by
  have hk := q.path.cost.terminal.slack
  have hh := hk.pay (by linarith only [hk.lle] : 2*tiny p.K p.σ ≤ 1)
    (by unfold rate; linarith only [ha,hk.le] : 2*rate+p.σ ≤ a-9*p.σ)
  exact hρ.step hν (by linarith only [hh])

set_option maxHeartbeats 900000 in
theorem Checks.choose (q : p.Checks B H) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hg : LowGap v m)
    (hρ : Shift μ ρ (p.K^(a-9*p.σ)/2)) (F : Batch (Slot X))
    (hc : F.count+1 ≤ p.names) (hf : F.All (Slot.Valid ρ (p.K^(4*p.D))))
    (he : 0 < ε) (he' : ε ≤ 1) (hw : work p.K p.D p.δ p.σ m ε ^ H ≤ log p.K) :
    ∃ (ν : Law X) (P : Type) (_ : Fintype P) (f : Signal ν P) (W : Matrix (X × V) X ℝ)
        (hν : Shift ρ ν (p.K^(2*rate))),
      p.Applies (restrictSignal v (hρ.trans hν).change.ac) f W m (p.β*ε) ∧
      F.All (Slot.Read ν f.v p.b) := by
  have ht := q.path.cost.terminal
  have hk := ht.slack
  have hm₀ : (p.m₀:ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ := p.m1.trans hm₀
  let G := F.push ⟨V,v.v⟩
  have hG : G.All (Slot.Valid ρ (p.K^(4*p.D))) :=
    Batch.all_push.mpr ⟨⟨(signal_bdd v).shift hρ,hv.dim.trans
      (rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd]))⟩,hf⟩
  have hc' : G.count ≤ p.names := by unfold G; rwa [Batch.count_push]
  obtain ⟨P,hP,f,hp,hd,hconst,hn⟩ := G.program hG
    (show 4*(2 + G.count) ≤ p.b by unfold b; linarith only [hc'])
  obtain ⟨hvn,hn⟩ := Batch.all_push.mp hn
  have hd' : (Fintype.card P:ℝ) ≤ p.K^(5*p.D) := by
    refine hd.trans (le_trans ?_ (program_bound q.name_dim hk))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (rpow_nonneg p.k0.le _))
  obtain ⟨ν,hν,hvc,hfc,hcc⟩ := regularize_program p (restrictSignal v hρ.change.ac)
    f hv.dim hd' (q.prog m hm₁ hm')
  have hμ := q.later ha hρ hν
  have hh := ht.data hm ha ha' hv hg hμ (restrictSignal f hν.change.ac) hd' hp
    (hvn.restrict hν.change.ac) (by
      obtain ⟨A,hA,he⟩ := hconst
      exact ⟨A,hA,fun x hx => he _ (hν.support hx)⟩) hvc hfc hcc
  have hlog := ht.log_lower.trans (log_le_log (zero_lt_one.trans_le p.m1) hm₀)
  have hβ := p.β_pos
  have hs := p.hσ
  obtain ⟨W,hW⟩ := t.tangent _ _ p.hk (by linarith only [p.hd]) (by norm_num [rate])
    (by norm_num [rate]) (by positivity) (by linarith only [hk.le]) p.b_one p.T_ge
    (by positivity) ((q.ε_le he).trans he') hlog (q.name_deg.trans hm₀)
    ((q.quantum m ε hm₀ hm' he he').2.trans hw) hh
  exact ⟨ν,P,hP,_,W,hν,hW,hn.imp fun _ h => h.restrict hν.change.ac⟩

end Plan
end LogRank.TangentCoarse

