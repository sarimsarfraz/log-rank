module
public import LogRank.PPTReflection.Spec

/-! Analytic entries for the full rectangle of state spaces. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Reflection
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Square (step step_zero step_flow delta halves reverse)

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype M] [Fintype N] [DecidableEq K] [DecidableEq L] [DecidableEq M] [DecidableEq N]

variable {G : State K} {W : State L} {V : State M} {R : State N}
    {D : I → Matrix L K ℂ} {E : I → Matrix N M ℂ}
    {Z : J → Matrix M K ℂ} {Y : J → Matrix N L ℂ}

def slope (G : State K) (W : State L) (V : State M) (R : State N)
    (D : I → Matrix L K ℂ) (E : I → Matrix N M ℂ) (Z : J → Matrix M K ℂ) (Y : J → Matrix N L ℂ)
    (p q : I × J) :=
  (G.A * (Z p.2)ᴴ * delta R V (E p.1)ᴴ * Y q.2 * D q.1 +
    G.A * (Z p.2)ᴴ * (E p.1)ᴴ * Y q.2 * delta G W (D q.1)).trace

variable (G W V R D E Z Y)

omit [Fintype I] [Fintype J] in
lemma entry_jet (p q : I × J) :
    Jet (entry G W V R D E Z Y p q) (slope G W V R D E Z Y p q) := by
  have hg := Flow.const_mul (G.A * (Z p.2)ᴴ) (step_flow R V (E p.1)ᴴ)
  simpa only [step_zero,slope] using!
    ((hg.mul_const (Y q.2)).mul (step_flow G W (D q.1))).tr

lemma energy_jet : Jet (energy G W V R D E Z Y) (∑ p, slope G W V R D E Z Y p p) :=
  Jet.sum fun i => entry_jet G W V R D E Z Y i i

lemma eval_jet (T : Mat (I × J)) :
    ∃ d, Jet (eval G W V R D E Z Y T) d :=
  ⟨_,Jet.sum fun p => Jet.sum fun q => (Jet.const (T p q)).mul (entry_jet G W V R D E Z Y p q)⟩

end LogRank.PPT.Reflection
