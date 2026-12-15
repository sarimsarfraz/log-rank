module
public import LogRank.TangentOptimize.Victory
public import LogRank.TangentOptimize.Remove
public import LogRank.TangentOptimize.Initial

/-! The contradiction iteration for a product fit. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

lemma step (hn : n < attempts J t.H) (h : t.ready n) : t.wins ∨ t.ready (n+1) := by
  obtain ⟨ν,q,b,f,h⟩ := h
  obtain ⟨g,η,w,p⟩ := h.choose
  rcases le_or_gt w (2*t.rad q) with hw|hw
  · exact Or.inr (p.remove hw hn)
  · exact p.large hn hw

lemma iterate (h : t.ready 0) : t.wins := by
  by_contra hn
  have hh (i : ℕ) (hi : i ≤ attempts J t.H) : t.ready i := by
    induction i with
    | zero => exact h
    | succ i ih => exact (t.step hi (ih (by omega))).resolve_left hn
  exact t.stop (hh _ le_rfl)

lemma solve (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ)
    (ha : ∀ j, Bdd t.μ (a j) 1) (hc : ∀ j, Bdd t.μ (c j) 1)
    (hs : ∀ x, 0 < t.μ x → t.s ≤ score (t.u x) (fit t.F a c x)) :
    t.wins := t.iterate (t.initial a c ha hc hs)

end Trial

end LogRank.TangentOptimize
