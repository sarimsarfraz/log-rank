module
public import LogRank.PPTSquare.Spec

/-! Differentiation before and after contracting the entry tensor. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Square
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq K] [DecidableEq L]

variable {G : State K} {W : State L} {D : I → Matrix L K ℂ}
  {Z : J → Mat K} {Y : J → Mat L}

def slope (G : State K) (W : State L) (D : I → Matrix L K ℂ) (Z : J → Mat K)
    (Y : J → Mat L) (p q : I × J) :=
  (G.A * (Z p.2)ᴴ * delta W G (D p.1)ᴴ * Y q.2 * D q.1 +
    G.A * (Z p.2)ᴴ * (D p.1)ᴴ * Y q.2 * delta G W (D q.1)).trace

variable (G W D Z Y)

omit [Fintype I] [Fintype J] in
lemma entry_jet (p q : I × J) :
    Jet (entry G W D Z Y p q) (slope G W D Z Y p q) := by
  have hg := Flow.const_mul (G.A * (Z p.2)ᴴ) (step_flow W G (D p.1)ᴴ)
  simpa only [step_zero,slope] using!
    ((hg.mul_const (Y q.2)).mul (step_flow G W (D q.1))).tr

lemma energy_jet : Jet (energy G W D Z Y) (∑ p, slope G W D Z Y p p) :=
  Jet.sum fun i => entry_jet G W D Z Y i i

lemma eval_jet (T : Mat (I × J)) :
    ∃ d, Jet (eval G W D Z Y T) d :=
  ⟨_,Jet.sum fun p => Jet.sum fun q => (Jet.const (T p q)).mul (entry_jet G W D Z Y p q)⟩

end LogRank.PPT.Square
