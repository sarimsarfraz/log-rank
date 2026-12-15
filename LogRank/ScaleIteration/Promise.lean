module

public import LogRank.ScaleIteration.Unstack

/-!
# Recursing on the size of the largest field
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

lemma pass {b : Pass} {c : ℝ}
    (ha : Advance) (ht : Terminal) (h : b.Ready replacementCheck)
    (hc : b.cost b.n ≤ c) (hp : Promise b.s.T b.mid b.m b.W' b.δ' b.c') :
    Promise b.s.T b.n b.m b.W b.δ c := by
  intro X _ μ F hF
  have hn : b.mid ≤ b.n := by
    have hn := b.hn
    unfold Pass.mid halfSize
    omega
  obtain ⟨ν,W,_,P,hν,hd,hp⟩ := run ha ht h hp hn (start h hF)
  refine ⟨ν,W,inferInstance,unstack _ b P,hν.mono hc,unstack_degree _ hd,?_⟩
  exact unstack_compare _ h (valid_shift hF hν) hp

def SmallBase : Prop :=
  ∀ {s n m W δ c a b}, SmallEnd s n m W δ c a b → Promise s.T n m W δ c

theorem promise {K T W δ c : ℝ} {n m : ℕ}
    (ha : Advance) (ht : Terminal) (hs : SmallBase)
    (h : Program replacementCheck K T n m W δ c) : Promise T n m W δ c := by
  induction h with
  | small _ hT he =>
    rw [← hT]
    exact hs he
  | step _ hT hr hc _ ih =>
    rw [← hT] at ih ⊢
    exact pass ha ht hr hc ih

#print axioms promise

end LogRank.ScaleIteration
