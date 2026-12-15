module
public import LogRank.TangentCoarse.Pairing

/-!
# A list of exact backwards tests valid uniformly on future trial laws
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m d : ℕ}
  {X U V Y Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  {μ ν : Law X} {v : Signal ν V} {u : X → U → ℝ} {y : X → Y → ℝ}

/-- A chain is recorded entirely on the terminal mark law. All later moves
use the same field values and the same advertised list of tests. -/
structure Chain (X V Y : Type) where
  z : X → V × Y → ℝ
  fields : Batch (Slot X)
  probes : Batch (Probe X V)

namespace Chain

structure Valid (c : Chain X V Y) (p : Plan t) (v : Signal ν V) (y : X → Y → ℝ)
    (m d : ℕ) : Prop where
  fields : c.fields.All (Slot.Valid ν (p.K^(4*p.D)))
  probes : c.probes.All (Probe.Valid ν p.K (p.K^(5*p.D)) (p.measure d))
  count : c.fields.count ≤ 2*d+1
  count' : c.probes.count ≤ d
  bdd : Bdd ν c.z (p.amp d)
  cert : Certificate ν c.z p.K (p.measure d)
  responds : ∀ {η : Law X} (hη : η.AC ν) {P : Type} [Fintype P] (f : Signal η P)
      {W : Matrix (X × V) X ℝ} {ε : ℝ}, 0 ≤ ε → ε ≤ p.β →
      p.Applies (restrictSignal v hη) f W m ε →
      c.fields.All (Slot.Read η f.v p.b) → c.probes.All (Probe.Ready η p.T p.β) →
      p.credit d ≤ response η c.z W y

lemma mismatch {s : ℝ} {B : Matrix U Y ℝ}
    (he : Bdd ν (u - fun x => B *ᵥ y x) s) {η : Law X} (hη : η.AC ν) :
    Bdd η (u - fun x => B *ᵥ y x) s := fun x hx => he x (hη x hx)

def last (u : X → U → ℝ) (v : X → V → ℝ) (A : Matrix V U ℝ) (D : Matrix U Y ℝ) :
    Chain X V Y :=
  ⟨liftField Dᵀ (liftField Aᵀ (seed X V)),
    (Batch.empty _).push ⟨V,v - fun x => A *ᵥ u x⟩,Batch.empty _⟩

theorem final_step (q : p.Costs) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    {A : Matrix V U ℝ} {D : Matrix U Y ℝ}
    (hv : 0 < Fintype.card V) (hd : (Fintype.card V:ℝ) ≤ p.K^p.D)
    (hA : Op A 2) (hD : Op D p.normalizer)
    (he : Bdd ν (v.v - fun x => A *ᵥ u x) p.mismatch)
    (hy : Bdd ν (u - fun x => D *ᵥ y x) (tiny p.K p.σ^18)) :
    (last u v.v A D).Valid p v y m 0 := by
  have hseed : Bdd ν (seed X V) 1 := fun x _ => (seed_norm X V hv x).le
  have hb := lift_bdd hA.transpose hseed
  rw [mul_one] at hb
  have ht := (Certificate.start X V ν p.hk hv).fixed (by norm_num : (1:ℝ) ≤ 2) hA.transpose
  refine ⟨?_,fun i => Empty.elim i,?_,?_,?_,?_,?_⟩
  · exact Batch.all_push.mpr ⟨⟨he.mono q.mismatch_le,
      hd.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd]))⟩,
      fun i => Empty.elim i⟩
  · change ((Batch.empty (Slot X)).push _).count ≤ _
    rw [Batch.count_push]
    norm_num [Batch.count,Batch.empty]
  · change (Batch.empty (Probe X V)).count ≤ _
    simp [Batch.count,Batch.empty]
  · exact (lift_bdd hD.transpose hb).mono (by rw [mul_comm]; exact p.amp_zero)
  · refine (ht.fixed p.normalizer_one hD.transpose).mono ?_
    linarith only [p.measure_zero]
  intro η hη P hP f W ε _ hε hW hfields _
  have hn := (Batch.all_push.mp hfields).1
  have h₁ := q.first (v := restrictSignal v hη) hv hd (mismatch he hη) hn hW hε
  have hsize : 2 ≤ p.top :=
    p.normalizer_ge.trans ((by linarith only [p.normalizer_ge,p.amp_zero] :
      p.normalizer ≤ p.amp 0).trans (p.amp_le (Nat.zero_le _)))
  have h₂ := q.pull hm hm' (mismatch hy hη) ((show Bdd η _ _ from fun x hx => hb x (hη x hx)).mono hsize) hW
  change 0.04 - (0:ℕ)*(2*p.charge) ≤ response η (liftField Dᵀ (liftField Aᵀ (seed X V))) W y
  push_cast
  linarith only [h₁,h₂,p.charge_le]

end Chain
end LogRank.TangentCoarse

