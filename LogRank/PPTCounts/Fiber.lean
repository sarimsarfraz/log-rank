module
public import LogRank.PPTView.Range
public import LogRank.PPTSites.Join
public import LogRank.PPTSample.Basic

/-! Entropy depends on the retained and omitted coordinate partitions. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Counts
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample

variable {X I J K L : Type}

lemma partitions {f : X → I} {g : X → J}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : I ≃ J, ∀ x, e (f x) = g x := by
  choose s hs using hf
  let a := g ∘ s
  have he (x : X) : a (f x) = g x := (h _ _).mp (hs _)
  have hi : Function.Injective a := by
    intro i j hij
    exact (hs i).symm.trans (((h (s i) (s j)).mpr hij).trans (hs j))
  have ht : Function.Surjective a := by
    intro j
    obtain ⟨x,rfl⟩ := hg j
    exact ⟨f x,he x⟩
  exact ⟨Equiv.ofBijective a ⟨hi,ht⟩,he⟩

lemma onto [Nonempty X] (e : I × J ≃ X) :
    Function.Surjective (fun x => (e.symm x).1) := by
  intro i
  let j := (e.symm (Classical.arbitrary X)).2
  exact ⟨e (i,j),by simp⟩

variable [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq K]

lemma entropy_eq (G : State X) (e : I × J ≃ X) (f : K × L ≃ X)
    (hl : ∀ x y, (e.symm x).1 = (e.symm y).1 ↔ (f.symm x).1 = (f.symm y).1)
    (hr : ∀ x y, (e.symm x).2 = (e.symm y).2 ↔ (f.symm x).2 = (f.symm y).2) :
    (G.retain e).H = (G.retain f).H := by
  have := G.nonempty
  obtain ⟨g,h⟩ := partitions (onto e) (onto f) hl
  rw [← (G.retain f).pull_entropy g,State.pull_retain]
  apply congrArg State.H
  exact G.retain_congr (fun x => (g.symm_apply_eq.mpr (h x).symm).symm) hr

end LogRank.PPT.Counts
