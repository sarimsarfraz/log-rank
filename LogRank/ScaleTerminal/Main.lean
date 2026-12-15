module
public import LogRank.ScaleTerminal.Comparison

/-!
# Terminal regularization of a pass

The bounded-size theorem is `small`. At larger sizes `terminal` simultaneously
regularizes the inputs and the full words, prunes the spectral expansion on
one support, and applies the smaller promise to a single collection.
-/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


private lemma shift_valid {X : Type} [Fintype X] {μ ν : Law X} {F : Collection X}
    {T W c : ℝ} {n : ℕ} (h : F.Valid μ T n W) (hs : Shift μ ν c) : F.Valid ν T n W :=
  ⟨h.count,h.lower,h.upper,h.dim,fun i => (h.unit i).shift hs⟩

theorem terminal : Terminal := by
  intro b ζ ε h recurs X _ μ F hf hz T f hd hh he h₀
  obtain ⟨S,hs⟩ := Source.prepare h T f hd hh he h₀
  obtain ⟨ρ,hρ,hr,hg⟩ := refresh_words h hs.pool hs.entries hs.count
  have hs' := hs.shift hρ
  have hf' := shift_valid hf hρ
  obtain ⟨σ,hσ,good⟩ := support h hs'.pool hr hf' hz hs'.entries hg hs'.count
  have hv := smaller_valid h hf' hs'.pool hσ
  obtain ⟨ν,W,fw,P,hν,hd',hp⟩ := recurs σ (S.next T ρ b) hv
  have hx : S.Fitted T ρ ν f b ζ := {
    ready := hs'
    valid := shift_valid hv hν
    support := fun _ h => hσ.support (hν.support h)
    heavy := fun x h => (good x (hν.support h)).1
    control := fun x h => (good x (hν.support h)).2
    positive := h.hζ }
  exact ⟨ν,W,fw,S.form T ρ b P,(hρ.trans hσ).step hν h.cost,
    S.degree T ρ b P hd',hx.compare h hf hp⟩

#print axioms terminal

end LogRank.ScaleTerminal
