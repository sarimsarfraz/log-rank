module

public import LogRank.RangeSpec

/-!
# Finite-output quantitative statements

The bound depends only on the number b of possible values and the
rank r of the full matrix. The expression includes rank zero.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank

def valueCost (b r : ℕ) : ℝ :=
  b * Real.exp (6 * 10^10 * (((b:ℝ) + 2) * Real.log (2 * ((r:ℝ) + 1))) ^ (3/4:ℝ))

def ComplexRangeStretched : Prop :=
  ∀ (b : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℂ),
    (Finset.univ.image f).card ≤ b →
      ∃ k : ℕ, ValueTree f k ∧ (k : ℝ) ≤ valueCost b (complexSparsity f) ∧
        ValueProtocol (fun x y => f (x + y)) (2*k) ∧
        ((2*k : ℕ) : ℝ) ≤ 2 * valueCost b (complexMatrix f).rank

def RealRangeStretched : Prop :=
  ∀ (b : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℝ),
    (Finset.univ.image f).card ≤ b →
      let r := (Matrix.of fun x y => f (x + y)).rank
      ∃ k : ℕ, ValueTree f k ∧ (k : ℝ) ≤ valueCost b r ∧
        ValueProtocol (fun x y => f (x + y)) (2*k) ∧
        ((2*k : ℕ) : ℝ) ≤ 2 * valueCost b r

end LogRank
