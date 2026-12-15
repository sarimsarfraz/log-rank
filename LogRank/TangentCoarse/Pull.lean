module
public import LogRank.TangentCoarse.Chain

/-!
# One backwards use of an optimizer route
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m d : ℕ} {A : ℝ}
  {X U V Y Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  {μ ν : Law X} {v : Signal ν V} {u : X → U → ℝ} {y : X → Y → ℝ}
  {z : X → Z → ℝ} {r : Route X U Z}

namespace Chain

def pull (c : Chain X V Z) (r : Route X U Z) (D : Matrix U Y ℝ) : Chain X V Y :=
  ⟨liftField Dᵀ (move r.old c.z),
    (c.fields.push ⟨r.I,r.variableField⟩).push ⟨U,r.residual⟩,
    c.probes.push ⟨r.I,move r.aux c.z⟩⟩

lemma old_bound (c : Chain X V Z)
    (hc : c.Valid p v z m d) (hν : ν.AC μ)
    (hr : r.Valid μ u z p.K p.D p.penalty₀ p.R A p.β) :
    Bdd ν (move r.old c.z) (p.penalty₀^2*p.amp d) :=
  move_bdd (fun x hx => hr.oldBound x (hν x hx)) hc.bdd

set_option maxHeartbeats 700000 in
theorem Valid.pull_step {c : Chain X V Z} (hc : c.Valid p v z m d)
    (q : p.Costs) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap) (hd : d+1 ≤ levels p.D)
    (hν : ν.AC μ) (hv : (Fintype.card V:ℝ) ≤ p.K^p.D)
    (hu : (Fintype.card U:ℝ) ≤ p.K^p.D)
    {D : Matrix U Y ℝ} (hD : Op D p.normalizer)
    (hy : Bdd ν (u - fun x => D *ᵥ y x) (tiny p.K p.σ^18))
    (hr : r.Valid μ u z p.K p.D p.penalty₀ p.R A p.β)
    (hA : 0 ≤ A) (hA' : A ≤ (p.J:ℝ)*(m:ℝ)^(0.005:ℝ)) :
    (c.pull r D).Valid p v y m (d+1) := by
  have haux := hr.certAux hν hc.cert
  have hold := hr.certOld hν hc.cert
  have hb := old_bound c hc hν hr
  have hp := p.hd
  have hu' := hu.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith : p.D ≤ 4*p.D))
  have hi' := hr.dim.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith : 4*p.D ≤ 5*p.D))
  refine ⟨?_,?_,?_,?_,(lift_bdd hD.transpose hb).mono (p.amp_step d),
    (hold.fixed p.normalizer_one hD.transpose).mono (p.measure_step d),?_⟩
  · refine Batch.all_push.mpr ⟨⟨?_,hu'⟩,Batch.all_push.mpr ⟨⟨?_,hr.dim⟩,hc.fields⟩⟩
    · exact fun x hx => hr.res x (hν x hx)
    · exact fun x hx => hr.var x (hν x hx)
  · exact Batch.all_push.mpr ⟨⟨haux.mono (p.aux_le d),hi'⟩,
      hc.probes.imp (fun _ h => h.mono (p.previous_le d))⟩
  · simp only [Chain.pull,Batch.count_push,Nat.cast_add,Nat.cast_one]
    linarith only [hc.count]
  · simp only [Chain.pull,Batch.count_push,Nat.cast_add,Nat.cast_one]
    linarith only [hc.count']
  intro η hη P hP f W ε hε hε' hW hn ht
  obtain ⟨hres,hn⟩ := Batch.all_push.mp hn
  obtain ⟨hvar,hn⟩ := Batch.all_push.mp hn
  obtain ⟨haux',ht⟩ := Batch.all_push.mp ht
  have h₀ := hc.responds hη f hε hε' hW hn ht
  have hη' : η.AC μ := fun x hx => hν x (hη x hx)
  have hv' := hv.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith : p.D ≤ 5*p.D))
  have hh : Bdd η c.z p.top := fun x hx =>
    (hc.bdd x (hη x hx)).trans (p.amp_le (Nat.le_of_succ_le hd))
  have h₁ : response η c.z W z - response η (move r.old c.z) W u ≤ p.charge := by
    have h := hr.transport hη' hv' p.b_one hε p.β_pos.le p.top_one hW hvar hres hh haux'
    exact (le_abs_self _).trans (h.trans (q.overhead hm hm' hA hA' hε'))
  have hh' : Bdd η (move r.old c.z) p.top :=
    fun x hx => (hb x (hη x hx)).trans (p.old_le hd)
  have h₂ := q.pull hm hm' (mismatch hy hη) hh' hW
  rw [p.credit_step]
  change _ ≤ response η (liftField Dᵀ (move r.old c.z)) W y
  linarith only [h₀,h₁,h₂]

end Chain
end LogRank.TangentCoarse

