module
public import LogRank.PPTSquare.Isometry

/-! A commuting square of four quantum channels. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Reflection
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Square (step step_zero step_flow delta halves reverse)

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype M] [Fintype N] [DecidableEq K] [DecidableEq L] [DecidableEq M] [DecidableEq N]

/-- An arbitrary family of Kraus matrices, including rectangular erasures. -/
structure Channel (G : State K) (W : State L) (D : I → Matrix L K ℂ) : Prop where
  old : G.A.PosDef
  new : W.A.PosDef
  iso : ∑ i, (D i)ᴴ * D i = 1
  push : ∑ i, D i * G.A * (D i)ᴴ = W.A

/-- Four channels. The two paths agree for every pair of Kraus indices. -/
structure Data (G : State K) (W : State L) (V : State M) (R : State N)
    (D : I → Matrix L K ℂ) (E : I → Matrix N M ℂ) (Z : J → Matrix M K ℂ) (Y : J → Matrix N L ℂ) :
    Prop where
  d : Channel G W D
  e : Channel V R E
  z : Channel G V Z
  y : Channel W R Y
  commute : ∀ i b, E i * Z b = Y b * D i

def entry (G : State K) (W : State L) (V : State M) (R : State N)
    (D : I → Matrix L K ℂ) (E : I → Matrix N M ℂ) (Z : J → Matrix M K ℂ) (Y : J → Matrix N L ℂ)
    (p q : I × J) (a : ℂ) :=
  (G.A * (Z p.2)ᴴ * step R V (E p.1)ᴴ a * Y q.2 * step G W (D q.1) a).trace

def energy (G : State K) (W : State L) (V : State M) (R : State N)
    (D : I → Matrix L K ℂ) (E : I → Matrix N M ℂ) (Z : J → Matrix M K ℂ) (Y : J → Matrix N L ℂ)
    (a : ℂ) := ∑ p, entry G W V R D E Z Y p p a

def eval (G : State K) (W : State L) (V : State M) (R : State N)
    (D : I → Matrix L K ℂ) (E : I → Matrix N M ℂ) (Z : J → Matrix M K ℂ) (Y : J → Matrix N L ℂ)
    (T : Mat (I × J)) (a : ℂ) := ∑ p, ∑ q, T p q * entry G W V R D E Z Y p q a

def gap (G : State K) (W : State L) (V : State M) (R : State N) : ℝ :=
  W.H + V.H - G.H - R.H

end LogRank.PPT.Reflection
