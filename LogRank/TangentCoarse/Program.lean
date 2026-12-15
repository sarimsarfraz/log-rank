module
public import LogRank.TangentCoarse.Batch

/-!
# Regularizing the trial program after the list of extra fields is known
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m L : ℕ} {K D σ a : ℝ}
  {X U V P : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype P]
  {μ ν ρ : Law X} {v : Signal μ V}

def Slot.Regular (ν : Law X) (K : ℝ) (e : Slot X) := Scalar ν K rate e.v

lemma Batch.regularize (F : Batch (Slot X)) (h : Regularization L)
    (hk : 2 ≤ K) (hd : 1 ≤ D) (hf : F.All (Slot.Valid μ (K^D)))
    (hsize : (2+log (2+F.count)+log (2*D)+1/rate)^L ≤ log K) :
    ∃ ν : Law X, Shift μ ν (K^(2*rate)) ∧ F.All (Slot.Regular ν K) := by
  obtain ⟨ν,hν,hc,_,_⟩ := h (V := fun i => (F.get i).Y) hk hd
    (by norm_num [rate] : 0 < rate) (by norm_num [rate] : rate < 2*rate)
    (by norm_num [rate]) (by rw [show 2*rate-rate = rate by ring]; exact hsize)
    (fun i => (hf i).2) μ (fun i => (F.get i).v)
      (fun i => (hf i).1.mono (by norm_num))
  exact ⟨ν,hν,hc⟩

def programSize (D m : ℝ) := 2+log 5+log (2*(2*((m+1)*(5*D))))+1/rate

lemma regularize_program (p : Plan t) (v : Signal μ V) (f : Signal μ P)
    (hv : (Fintype.card V:ℝ) ≤ p.K^p.D) (hf : (Fintype.card P:ℝ) ≤ p.K^(5*p.D))
    (hm : programSize p.D m ^ t.G ≤ log p.K) :
    ∃ ν : Law X, Shift μ ν (p.K^(2*rate)) ∧ Scalar ν p.K rate v.v ∧
      Scalar ν p.K rate (f.copies m).v ∧
      Scalar ν p.K rate ((f.copies m).prod (f.copies m)).v := by
  let D := ((m:ℝ)+1)*(5*p.D)
  have hd : p.D ≤ D :=
    le_trans (by linarith only [p.d0] : p.D ≤ 5*p.D)
      (le_mul_of_one_le_left (by linarith only [p.d0]) (by simp))
  have hd' := p.d1.trans hd
  have hd'' : p.K^D ≤ p.K^(2*D) := rpow_le_rpow_of_exponent_le p.k1 (by linarith)
  have hp := power_dim p.hk (by linarith only [p.d0]) hf (le_refl m)
  have hpair : (Fintype.card ((Fin m → P) × (Fin m → P)):ℝ) ≤ p.K^(2*D) := by
    rw [Fintype.card_prod,Nat.cast_mul,two_mul,rpow_add p.k0]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) hp
  let F := (((Batch.empty (Slot X)).push
    ⟨_,((f.copies m).prod (f.copies m)).v⟩).push ⟨_,(f.copies m).v⟩).push ⟨_,v.v⟩
  have hc : F.All (Slot.Valid μ (p.K^(2*D))) := by
    refine Batch.all_push.mpr ⟨⟨signal_bdd v,?_⟩,Batch.all_push.mpr
      ⟨⟨signal_bdd (f.copies m),hp.trans hd''⟩,Batch.all_push.mpr
        ⟨⟨signal_bdd _,hpair⟩,fun i => Empty.elim i⟩⟩⟩
    exact hv.trans ((rpow_le_rpow_of_exponent_le p.k1 hd).trans hd'')
  obtain ⟨ν,hν,hc⟩ := F.regularize t.reg p.hk (by linarith : 1 ≤ 2*D) hc (by
    have hcount : F.count = 3 := by
      unfold F
      rw [Batch.count_push,Batch.count_push,Batch.count_push]
      norm_num [Batch.count,Batch.empty]
    rw [hcount,show (2:ℝ)+3 = 5 by norm_num]
    exact hm)
  exact ⟨ν,hν,hc none,hc (some none),hc (some (some none))⟩

namespace Plan

lemma TerminalChecks.data {b : ℝ} (q : p.TerminalChecks) (hm : p.m₀ ≤ m)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hv : Ready v p.K p.D p.σ a (p.Q m))
    (hg : LowGap v m) (hν : Shift μ ν (p.K^(a-9*p.σ))) (f : Signal ν P)
    (hd : (Fintype.card P:ℝ) ≤ p.K^(5*p.D)) (hp : 0 < Fintype.card P)
    (hn : Named ν f.v v.v b) (hconst : Named ν f.v (fun _ (_ : Unit) => 1) b)
    (hc : Scalar ν p.K rate v.v) (hf : Scalar ν p.K rate (f.copies m).v)
    (hh : Scalar ν p.K rate ((f.copies m).prod (f.copies m)).v) :
    Data (restrictSignal v hν.change.ac) f p.K (5*p.D) rate (p.σ/10^5) b m := by
  exact ⟨hv.lower,hv.dim.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd])),
    hd,stable_dilute (v := v) q.slack ha ha' hv.iso hv.scalar hν,hn,hconst,hc,hf,hh,
    copiesAt m,copies_ge (p.hm.trans hm),q.entropy hm ha ha' hv hg hν hd hp⟩

def names (p : Plan t) := 10^8*(p.D+1)^2 + 2*(levels p.D:ℝ) + 20
def b (p : Plan t) := 4*(2+p.names)

lemma names_pos (p : Plan t) : 0 < p.names := by
  have hd := p.d0
  unfold names
  positivity

lemma b_one (p : Plan t) : 1 ≤ p.b := by
  unfold b
  linarith only [p.names_pos]

lemma program_bound (h : (2+p.names)*tiny p.K p.σ ≤ 1) (q : Slack p.K p.σ) :
    2+p.names*p.K^(4*p.D) ≤ p.K^(5*p.D) := by
  have hp := one_le_rpow p.k1 (by linarith only [p.hd] : 0 ≤ 4*p.D)
  exact le_trans (by linarith only [hp] : 2+p.names*p.K^(4*p.D) ≤ (2+p.names)*p.K^(4*p.D))
    (q.pay h (by linarith only [q.le,p.hd]))

end Plan
end LogRank.TangentCoarse

