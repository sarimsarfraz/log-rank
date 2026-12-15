module
public import LogRank.ScaleTerminal.Forms

/-! At the surviving labels each permitted observation has a bounded expression
of the same weight and a uniform approximation error. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Source
variable {X : Type} [Fintype X] {F : Collection X} {p : ℕ} {S : Source X F.Z p}
  {T : Tape X F.Z p} {μ ν : Law X} {b : Pass} {f : X → F.Z → ℝ} {ζ c : ℝ}

lemma Ready.shift (h : S.Ready T μ f b) (hs : Shift μ ν c) :
    S.Ready T ν f b :=
  ⟨h.pool.shift hs,h.entries,h.count,fun x hx => h.active x (hs.support hx)⟩

structure Fitted (S : Source X F.Z p) (T : Tape X F.Z p) (μ ν : Law X)
    (f : X → F.Z → ℝ) (b : Pass) (ζ : ℝ) : Prop where
  ready : S.Ready T μ f b
  valid : (S.next T μ b).Valid ν b.s.T b.mid b.W'
  support : ∀ x, 0 < ν x → 0 < μ x
  heavy : ∀ x, 0 < ν x → (S.pool T).Heavy μ b ζ x
  control : ∀ x, 0 < ν x → ∀ q i t, (S.entries T q).Controlled μ b ζ i t x
  positive : 0 < ζ

namespace Fitted
variable (h : S.Fitted T μ ν f b ζ)
include h

lemma bounded (i : F.L) (a : T.Tag) (ha : T.permitted b.mid i a) :
    Bdd ν (S.expression T μ b i a).eval b.total := by
  have he := (S.valid h.ready i a ha).bdd h.valid (Numeric.raw b)
  exact fun x hx => (he x hx).trans (Numeric.cover b)

lemma observed (i : F.L) (a : T.Tag) :
    Bdd ν (T.observed f (F.retained b.mid b.W) i a) b.total := by
  intro x hx
  have hy := h.support x hx
  change vnorm (fun z => T.apply f (F.retained b.mid b.W) a x ⟨i,z⟩) ≤ b.total
  rw [show (fun z => T.apply f (F.retained b.mid b.W) a x ⟨i,z⟩) =
    component (F := F) i *ᵥ T.apply f (F.retained b.mid b.W) a x from
    funext fun z => (component_apply i _ z).symm]
  rcases a with _|(_|⟨j,y⟩)
  · rw [Tape.apply,h.ready.active x hy]
    exact (Entry.applied h.ready.pool (h.ready.entries none) i (S.point_unit T) hy).trans
      (Numeric.total_raw b)
  · rw [Tape.apply,Tape.recorded,← retained_eval F (S.pool T) μ]
    exact h.bounded i (some none) (Or.inr rfl) x hx
  · simp only [Tape.apply,Tape.recorded]
    rw [← S.recorded_apply T j]
    exact (Entry.applied h.ready.pool (h.ready.entries (some j)) i y.property hy).trans
      (Numeric.total_raw b)

lemma approximation (i : F.L) (a : T.Tag) :
    Bdd ν (T.observed f (F.retained b.mid b.W) i a -
      (S.expression T μ b i a).eval) (b.trimError ζ) := by
  intro x hx
  have hy := h.support x hx
  have hh := h.heavy x hx
  rw [Pi.sub_apply]
  have ha : T.observed f (F.retained b.mid b.W) i a x =
      component (F := F) i *ᵥ T.apply f (F.retained b.mid b.W) a x :=
    funext fun z => (component_apply i _ z).symm
  rw [ha]
  rcases a with _|(_|⟨j,y⟩)
  · rw [Tape.apply,h.ready.active x hy]
    exact Entry.error h.ready.pool (h.ready.entries none) i (S.point_unit T) hy h.positive.le
      hh (h.control x hx none i)
  · rw [Tape.apply,Tape.recorded,expression,retained_eval,sub_self,vnorm_zero]
    exact Numeric.trim_nn b h.positive.le
  · simp only [Tape.apply,Tape.recorded]
    rw [← S.recorded_apply T j]
    exact Entry.error h.ready.pool (h.ready.entries (some j)) i y.property hy h.positive.le
      hh (h.control x hx (some j) i)

end Fitted
end Source
end LogRank.ScaleTerminal
