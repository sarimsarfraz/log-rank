module

public import LogRank.TwoThirdsSpec

/-!
# Two-thirds exponent for parity trees, exact character queries and bit protocols
-/

@[expose] public section
noncomputable section
namespace LogRank
open Real Finset
open scoped Classical

def XorTwoThirds : Prop :=
  ∀ (n : ℕ) (f : Cube n → Bool),
    ∃ k : ℕ, ParityTree f k ∧ (k:ℝ) ≤ twoThirdsCost (sparsity f)

def AbelianTwoThirds : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → Bool),
    ∃ k : ℕ, CharacterTree f k ∧ (k:ℝ) ≤ twoThirdsCost (sparsity f) ∧
      Protocol (fun x y => f (x+y)) (2*k) ∧
      ((2*k:ℕ):ℝ) ≤ 2 * twoThirdsCost (additionMatrix f).rank

def ComplexRangeTwoThirds : Prop :=
  ∀ (b : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℂ),
    (univ.image f).card ≤ b →
      ∃ k : ℕ, ValueTree f k ∧ (k:ℝ) ≤ twoThirdsValueCost b (complexSparsity f) ∧
        ValueProtocol (fun x y => f (x+y)) (2*k) ∧
        ((2*k:ℕ):ℝ) ≤ 2 * twoThirdsValueCost b (complexMatrix f).rank

def RealRangeTwoThirds : Prop :=
  ∀ (b : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℝ),
    (univ.image f).card ≤ b →
      let r := (Matrix.of fun x y => f (x+y)).rank
      ∃ k : ℕ, ValueTree f k ∧ (k:ℝ) ≤ twoThirdsValueCost b r ∧
        ValueProtocol (fun x y => f (x+y)) (2*k) ∧
        ((2*k:ℕ):ℝ) ≤ 2 * twoThirdsValueCost b r

end LogRank
