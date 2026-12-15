module
public import LogRank.PPTSites.Base

/-! Conditional mutual information and a simultaneous reflection principle. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- The first subsystem is erased. -/
def first (e : (I × J) × K ≃ X) : I × (J × K) ≃ X :=
  (Equiv.prodAssoc I J K).symm.trans e

/-- The second subsystem is erased. -/
def second (e : (I × J) × K ≃ X) : J × (I × K) ≃ X :=
  (Equiv.prodAssoc J I K).symm.trans ((Equiv.prodCongr (Equiv.prodComm J I) (Equiv.refl K)).trans e)

def conditional [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (G : State X) (e : (I × J) × K ≃ X) : ℝ :=
  (G.pull (first e)).rightMarg.H + (G.pull (second e)).rightMarg.H -
    G.H - (G.pull e).rightMarg.H

def original (e : (I × J) × K ≃ X) (M : Mat X) : Mat (I × J) :=
  Matrix.of fun a b => ∑ k, M (e (a,k)) (e (b,k))

/-- Keep I from the first copy and J from the second. -/
def cross (e : (I × J) × K ≃ X) (M : Mat (X × X)) : Mat (I × J) :=
  Matrix.of fun a b => ∑ u : J × K, ∑ v : I × K,
    M (first e (a.1,u),second e (a.2,v)) (first e (b.1,u),second e (b.2,v))

def readout (T M : Mat I) := (T * M).trace.re

def Reflects (G : State X) (R : State (X × X)) [DecidableEq X] : Prop :=
  R.leftMarg.A = G.A ∧ R.rightMarg.A = G.Aᵀ ∧
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (e : (I × J) × K ≃ X) (T : Mat (I × J)), Test T →
      |readout T (original e G.A) - readout (pt T) (cross e R.A)| ≤
        Real.sqrt (2 * conditional G e)

/-- A single choice for every coordinate decomposition, including
all cuts of the tensor product. Neither marginal is perturbed. -/
def ReflectionTheorem : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (G : State X),
    ∃ R : State (X × X), Reflects G R
end LogRank.PPT.Mirror
