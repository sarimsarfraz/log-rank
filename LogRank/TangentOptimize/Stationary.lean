module
public import LogRank.TangentOptimize.Inverse

/-! The stationary point, with the two constant fields removed by the tangent. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


structure Point (X Y Z V : Type) where
  Q : Matrix Y (V × V) ℝ
  F : Matrix Y V ℝ
  T : Matrix Z V ℝ
  x : X → V → ℝ
  h : X → Y → ℝ
  c : V → ℝ
  d : Z → ℝ

namespace Point

variable (g : Point X Y Z V)

def J (z : X) := jac g.Q g.F (g.x z)

def remainder (H : ℝ) (z : X) :=
  H^2 • ((g.J z)ᵀ *ᵥ g.h z) - (penaltyMap g.T *ᵥ g.x z + g.c)

def output (H : ℝ) : Route X Y Z where
  I := V
  variableField := normalized H g.x
  residual := g.h
  aux z := solve H g.T (g.J z)
  old z := g.J z * solve H g.T (g.J z)

structure Good (μ : Law X) (u : X → Y → ℝ) (y : X → Z → ℝ)
    (K D H R A β : ℝ) : Prop where
  base : 2 ≤ K
  dim : 1 ≤ D
  dimV : (Fintype.card V : ℝ) ≤ K^(4*D)
  dimY : (Fintype.card Y : ℝ) ≤ K^(3*D)
  low : 100 ≤ R
  oneH : 1 ≤ H
  hH : H ≤ R
  oneA : 1 ≤ A
  hA : A ≤ R
  normQ : Op g.Q A
  normF : Op g.F R
  normT : Op g.T R
  normX : Bdd μ g.x H
  normH : Bdd μ g.h 1
  normC : vnorm g.c ≤ R^3
  normD : vnorm g.d ≤ R^3
  residual : ∀ z, 0 < μ z → g.h z = u z - polynomial g.Q g.F (g.x z)
  next : ∀ z, 0 < μ z → y z = g.T *ᵥ g.x z - g.d
  error : Bdd μ (g.remainder H) (2*R^3*β)
  precision : 0 < β

end Point

end LogRank.TangentOptimize
