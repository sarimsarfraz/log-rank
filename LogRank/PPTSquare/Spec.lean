module
public import LogRank.PPTPower.Analytic

/-! A pair of superoperators and the scalar functions used on the strip. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Square
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- A trace-preserving transition, with two compatible families of coordinates. -/
structure Data (G : State K) (W : State L) (D : I → Matrix L K ℂ)
    (Z : J → Mat K) (Y : J → Mat L) : Prop where
  old : G.A.PosDef
  new : W.A.PosDef
  iso : ∑ i, (D i)ᴴ * D i = 1
  push : ∑ i, D i * G.A * (D i)ᴴ = W.A
  cols : ∑ b, (Z b)ᴴ * Z b = 1
  rows : ∑ b, Z b * (Z b)ᴴ = 1
  nextCols : ∑ b, (Y b)ᴴ * Y b = 1
  nextRows : ∑ b, Y b * (Y b)ᴴ = 1
  move : ∀ i b, D i * Z b = Y b * D i
  swap : ∀ i b, (D i)ᴴ * Y b = Z b * (D i)ᴴ

def cost (G : State K) (Z : J → Mat K) : ℝ :=
  -(∑ b, (Z b * G.A * (Z b)ᴴ * G.logM).trace.re) - G.H

def step (G : State K) (W : State L) (D : Matrix L K ℂ) (z : ℂ) :=
  W.cp z * D * G.cp (-z)

def entry (G : State K) (W : State L) (D : I → Matrix L K ℂ) (Z : J → Mat K)
    (Y : J → Mat L) (p q : I × J) (z : ℂ) :=
  (G.A * (Z p.2)ᴴ * step W G (D p.1)ᴴ z * Y q.2 * step G W (D q.1) z).trace

def energy (G : State K) (W : State L) (D : I → Matrix L K ℂ) (Z : J → Mat K)
    (Y : J → Mat L) (z : ℂ) := ∑ p, entry G W D Z Y p p z

def eval (G : State K) (W : State L) (D : I → Matrix L K ℂ) (Z : J → Mat K)
    (Y : J → Mat L) (T : Mat (I × J)) (z : ℂ) :=
  ∑ p, ∑ q, T p q * entry G W D Z Y p q z

def delta (G : State K) (W : State L) (D : Matrix L K ℂ) :=
  W.logM * D - D * G.logM

lemma step_zero (G : State K) (W : State L) (D : Matrix L K ℂ) : step G W D 0 = D := by
  simp only [step,neg_zero,State.cp_zero,Matrix.one_mul,Matrix.mul_one]

lemma step_flow (G : State K) (W : State L) (D : Matrix L K ℂ) :
    Flow (step G W D) (delta G W D) := by
  simpa only [step,delta,neg_zero,State.cp_zero,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_neg,sub_eq_add_neg] using! (W.analytic.mul_const D).mul G.inverse

end LogRank.PPT.Square
