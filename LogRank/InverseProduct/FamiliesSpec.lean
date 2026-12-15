module
public import LogRank.InverseProduct.Spec
public import LogRank.SimpleDegree.Exceptional.FactorSpec

/-! Unconditional two-thirds targets restricted to specified maximal groups. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


/-- The test is applied separately to each group. -/
def OnMaximal (P : GroupProperty) (A : ℝ) : Prop :=
  ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S],
    (∀ e : Idem S, P (MaxGroup e)) → ∀ f : S → Bool,
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ Real.exp (3000*A * Real.log (2+((table f).rank:ℝ))^(2/3:ℝ))

def SolvableMaximal : Prop := OnMaximal (fun G _ => Group.IsSolvable G) (10^17)

def StructuralMaximal : Prop :=
  OnMaximal (fun G _ => OnFactors G StructuralFactor) (10^23)

def ConcreteMaximal : Prop :=
  OnMaximal (fun G _ => OnFactors G ConcreteFactor) (10^23)

end LogRank.InverseProduct
