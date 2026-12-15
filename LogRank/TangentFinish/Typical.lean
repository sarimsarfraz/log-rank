module
public import LogRank.TangentFinish.Samples

/-! One simultaneous family of bounds for the independent labels. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {G : Measurement Bool I} {z : ℂ} {x y : X}

def strength (S Z : ℝ) := 2*Z*channelCost S Z

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

lemma typical_tests (h : Grouping) (hn : NoProduct u q p (m+1) m₀ A)
    (hi : u.ensemble.Isotropic 2) (hc : Scalar μ k 1 u.v)
    (hg : ∀ i, Op (G.F i) 1) (hz : z.re = 1)
    (hp : Usual μ q 11996 (fun y => ∀ l : Outcome (bandWidth D S), l ≠ 0 →
      Ready (component u m l y (G.F false)) S p)) :
    Usual (μ.samples Bool) q 9998 (fun w =>
      Tests (repack m (inserted u m D S p G z (w true) (w false)))
        (strength S Z) (S^1000)) := by
  apply Usual.independent (Q := fun x y =>
      Tests (repack m (inserted u m D S p G z x y)) (strength S Z) (S^1000))
    (hp.weaken g.room (by decide)) g.room
  intro y hy hr
  let F (l : Outcome (bandWidth D S)) (x : X) := l ≠ 0 →
    Tests (Coord.lift (component u m l y (G.F false) *ᵥ u.v x)) (channelCost S Z) (S^1000)
  have he (l : Outcome (bandWidth D S)) : Usual μ q 10000 (F l) := by
    by_cases hl : l = 0
    · exact Usual.everywhere (fun x _ hn => (hn hl).elim)
    · exact (h g hn hi hc _ (hr l hl)).mono (fun _ _ ht _ => ht)
  have hall := Usual.every g.room (by decide : 100 ≤ 9999)
    ((g.levels_le.trans g.size).trans g.room.short) he
  exact hall.mono (fun x hx hh => g.combine hx hy hz hg hh)

end Budget
end LogRank.TangentArity.Cut
