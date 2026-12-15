module

public import LogRank.ScaleIteration.Record
public import LogRank.ScaleIteration.Cost

/-!
# Running a pass forward and reconstructing the model backward
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {X : Type} [Fintype X] {F : Collection X} {μ ν ρ : Law X}
  {b : Pass} {k : ℕ} {T : Tape X F.Z b.p} {f g : X → F.Z → ℝ}

def Outcome (b : Pass) {X : Type} [Fintype X] {F : Collection X} (μ : Law X) (k : ℕ)
    (T : Tape X F.Z b.p) (f : X → F.Z → ℝ) : Prop :=
  ∃ (ν : Law X) (W : Type) (_ : Fintype W) (P : T.Form W),
    Shift μ ν (b.cost k) ∧ T.Degree P b.mid ∧
      T.Compare ν f (F.retained b.mid b.W) P b.mid b.m (tolerance b k)

lemma finish_low (ht : Terminal) (h : b.Ready replacementCheck)
    (hp : Promise b.s.T b.mid b.m b.W' b.δ' b.c') (s : State b μ b.mid T f) :
    Outcome b μ b.mid T f := by
  obtain ⟨ζ,ε,hζ⟩ := h.tail
  obtain ⟨ν,W,_,P,hν,hP,hc⟩ := ht hζ hp F s.valid (output_size h s.valid) T f
    s.count_le s.last s.recorded s.high
  exact ⟨ν,W,inferInstance,P,hν,hP,compare_mono hc (tolerance_mid b)⟩

lemma recover_step (h : b.Ready replacementCheck)
    (hk : b.mid < k) (hk' : k ≤ b.n) {C : Chart X F.Z b.p}
    {Γ : Mat C.H} {hp : Γ.PosSemidef}
    (hc : (b.step k hk hk').Compares ν T f g (F.retained b.mid b.W) C hp)
    (hv : F.Valid ν b.s.T b.n b.W)
    (hν : Shift μ ν (b.s.K^(b.rate k+2*b.gap)))
    (o : Outcome b ν (k-1) (extend T C) g) :
    Outcome b μ k T f := by
  obtain ⟨ρ,W,_,P,hρ,hP,ht⟩ := o
  let a := (b.step k hk hk').B₀
  refine ⟨ρ,W ⊕ C.H,inferInstance,recover T C hp a P,hν.step hρ (h.cost k hk hk'),
    recover_degree T C hp a hP,?_⟩
  refine compare_mono ?_ (tolerance_step h hk hk')
  exact backstep hc (hρ.mono (h.later k hk hk')) (valid_shift hv hρ)
    (tolerance_nn b (k-1)) ht

/-- The tape gains one chart at each decrease of the active level. Its model
is then lifted over a fixed final law, one independent Gaussian block at a time. -/
theorem run (ha : Advance) (ht : Terminal) (h : b.Ready replacementCheck)
    (hp : Promise b.s.T b.mid b.m b.W' b.δ' b.c')
    (hk : b.mid ≤ k) (s : State b μ k T f) : Outcome b μ k T f := by
  induction k using Nat.strong_induction_on generalizing μ T f with
  | ind k ih =>
    rcases hk.eq_or_lt with rfl | hk
    · exact finish_low ht h hp s
    have hk' := (Nat.le_add_left _ _).trans s.count
    obtain ⟨ν,g,C,Γ,hΓ,hν,s',hc⟩ := record ha h s hk hk'
    have hn : k-1 < k := by omega
    exact recover_step h hk hk' hc s'.valid hν (ih (k-1) hn (by omega) s')

#print axioms run

end LogRank.ScaleIteration
