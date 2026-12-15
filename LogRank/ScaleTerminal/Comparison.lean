module
public import LogRank.ScaleTerminal.Interpret
public import LogRank.ScaleTerminal.Scaled

/-! Composition of the pruning and recursive errors in every permitted mixed test. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Source.Fitted
variable {X W : Type} [Fintype X] [Fintype W] {F : Collection X} {p : ℕ}
  {S : Source X F.Z p} {T : Tape X F.Z p} {μ ν ρ : Law X}
  {b : Pass} {f : X → F.Z → ℝ} {ζ ε : ℝ}

lemma compare (h : S.Fitted T μ ν f b ζ) (ht : b.Tail ζ ε)
    (hf : F.Valid ρ b.s.T b.n b.W) {P : (S.next T μ b).Form W}
    (hp : (S.next T μ b).Compare ν P b.m b.δ') :
    T.Compare ν f (F.retained b.mid b.W) (S.form T μ b P) b.mid b.m b.η := by
  intro I J _ _ _ _ a d had s t hs ht' A hA
  have hm : Fintype.card I + Fintype.card J ≤ b.m :=
    (Nat.add_le_add (card_budget hf a) (card_budget hf d)).trans had
  let x := fun i => S.expression T μ b (a i) (s i)
  let y := fun j => S.expression T μ b (d j) (t j)
  have he : |actualTest ν A (fun i => T.observed f (F.retained b.mid b.W) (a i) (s i))
        (fun j => T.observed f (F.retained b.mid b.W) (d j) (t j)) -
      actualTest ν A (fun i => (x i).eval) (fun j => (y j).eval)| ≤ b.η/2 :=
    (scaled_change hA hm (Numeric.total b) (Numeric.trim_nn b h.positive.le)
      (fun i => h.observed (a i) (s i)) (fun i => h.bounded (a i) (s i) (hs i))
      (fun j => h.observed (d j) (t j)) (fun j => h.bounded (d j) (t j) (ht' j))
      (fun i => h.approximation (a i) (s i))
      (fun j => h.approximation (d j) (t j))).trans ht.approximate
  have hr : |actualTest ν A (fun i => (x i).eval) (fun j => (y j).eval) -
      formalTest A (fun i => (x i).poly P) (fun j => (y j).poly P)| ≤ b.η/2 :=
    (Expansion.compare hp b.hδ'.le (Numeric.raw b) (Numeric.count b)
      (Numeric.cover b) hm x y (d := fun i => F.weight (a i)) (e := fun j => F.weight (d j))
      had (fun i => S.valid h.ready (a i) (s i) (hs i))
      (fun j => S.valid h.ready (d j) (t j) (ht' j)) hA).trans ht.recurse
  rw [show (fun i => T.predicted (S.form T μ b P) (a i) (s i)) =
      (fun i => (x i).poly P) from funext fun i => S.predicted T μ b P (a i) (s i),
    show (fun j => T.predicted (S.form T μ b P) (d j) (t j)) =
      (fun j => (y j).poly P) from funext fun j => S.predicted T μ b P (d j) (t j)]
  exact (abs_sub_le _ _ _).trans ((add_le_add he hr).trans (by linarith))

end Source.Fitted
end LogRank.ScaleTerminal
