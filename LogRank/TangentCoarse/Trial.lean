module
public import LogRank.TangentCoarse.Choice

/-!
# The prepared test works on every permitted future trial
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m B H d : ℕ} {a : ℝ}
  {X V Y : Type} [Fintype X] [Fintype V] [Fintype Y]
  {μ ν ρ : Law X} {v : Signal μ V} {y : X → Y → ℝ} {c : Chain X V Y}

namespace Plan

lemma Checks.request (q : p.Checks B H)
    (hν : Shift μ ν (p.K^(a-9*p.σ)/4)) (hρ : Change ν ρ (p.K^(a-17*p.σ))) :
    Shift μ ρ (p.K^(a-9*p.σ)/2) := by
  have hk := q.path.cost.terminal.slack
  have hh := hk.pay (by linarith only [hk.lle] : 4*tiny p.K p.σ ≤ 1)
    (by linarith only [p.hσ] : a-17*p.σ+p.σ ≤ a-9*p.σ)
  exact hν.step hρ (by linarith only [hh])

lemma Checks.respond (q : p.Checks B H) (hd : d ≤ levels p.D)
    (hc : c.Valid p v y m d)
    {η : Law X} (hη : η.AC μ) {P : Type} [Fintype P] {f : Signal η P}
    {W : Matrix (X × V) X ℝ} {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hW : p.Applies (restrictSignal v hη) f W m (p.β*ε))
    (hn : c.fields.All (Slot.Read η f.v p.b)) (ht : c.probes.All (Probe.Ready η p.T p.β)) :
    gain p.K p.D p.δ B ≤ response η (p.top⁻¹ • c.z) W y := by
  have hh := hc.responds hη f (mul_nonneg p.β_pos.le hε.le)
    (mul_le_of_le_one_right p.β_pos.le hε') hW hn ht
  rw [response_scale,le_inv_mul_iff₀ (zero_lt_one.trans_le p.top_one),mul_comm]
  exact q.gain_bound.trans ((p.credit_le hd).trans hh)

set_option maxHeartbeats 800000 in
theorem Checks.trial (q : p.Checks B H)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hg : LowGap v m)
    (hd : d ≤ levels p.D) (hc : c.Valid p v y m d)
    (hν : Shift μ ν (p.K^(a-9*p.σ)/4)) (ht : c.probes.All (Probe.Ready ν p.T p.β))
    (hy : Bdd μ y 1) (hY : (Fintype.card Y:ℝ) ≤ p.K^p.D) :
    Trial ν y (p.top⁻¹ • c.z) p.K p.D p.δ p.σ a t.C m t.L B H := by
  intro ρ hρ I hI Z hZ g ε hi hz hb he he' hw
  have hμ := q.request hν hρ
  let extra : Batch (Slot X) := ⟨I,fun i => ⟨Z i,g i⟩⟩
  let F : Batch (Slot X) := (c.fields.join extra).push ⟨Y,y⟩
  have hd' : p.K^p.D ≤ p.K^(4*p.D) := rpow_le_rpow_of_exponent_le p.k1
    (by linarith only [p.hd])
  have hf : F.All (Slot.Valid ρ (p.K^(4*p.D))) :=
    Batch.all_push.mpr ⟨⟨hy.shift hμ,hY.trans hd'⟩,Batch.all_join.mpr
      ⟨hc.fields.imp (fun _ h => h.restrict hμ.change.ac),fun i => ⟨hb i,(hz i).trans hd'⟩⟩⟩
  have hsize : F.count+1 ≤ p.names := by
    have he : extra.count ≤ 10^8*(p.D+1)^2 := hi
    unfold F names
    rw [Batch.count_push,Batch.count_join]
    linarith only [he,hc.count,(Nat.cast_le (α := ℝ)).mpr hd]
  obtain ⟨η,P,hP,f,W,hη,hW,hn⟩ :=
    q.choose ha ha' hm hm' hv hg hμ F hsize hf he he' hw
  have hρ' : Shift ν ρ (p.K^(a-17*p.σ)) := hρ
  obtain ⟨hyn,hn⟩ := Batch.all_push.mp hn
  obtain ⟨hn,hgn⟩ := Batch.all_join.mp hn
  have ht' := ht.imp fun _ h => h.restrict (hρ'.trans hη).change.ac
  have hm₀ : (p.m₀:ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨η,P,hP,restrictSignal v (hμ.trans hη).change.ac,f,W,p.b,p.T,p.β*ε,hη,
    p.b_one,q.name_bound,q.name_deg.trans hm₀,p.T_ge,(q.quantum m ε hm₀ hm' he he').1,
    q.ε_le he,hW,hyn,fun i => hgn i,q.respond hd hc (hμ.trans hη).change.ac he he' hW hn ht'⟩

end Plan
end LogRank.TangentCoarse

