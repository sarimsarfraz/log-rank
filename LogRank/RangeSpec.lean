module

public import Challenge

/-! Character trees and deterministic protocols with an arbitrary leaf alphabet. -/
@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate
namespace LogRank

variable {G : Type} [AddCommGroup G]

inductive ValueTree {Z : Type} : (G → Z) → ℕ → Prop
  | leaf (b : Z) (n : ℕ) : ValueTree (fun _ => b) n
  | ask (q : AddChar G ℂ) (F : ℂ → G → Z) (n : ℕ)
      (child : ∀ z, ValueTree (F z) n) :
      ValueTree (fun x => F (q x) x) (n + Nat.clog 2 (addOrderOf q))

inductive ValueProtocol {X Y Z : Type} : (X → Y → Z) → ℕ → Prop
  | leaf (b : Z) (n : ℕ) : ValueProtocol (fun _ _ => b) n
  | alice (q : X → Bool) (F : Bool → X → Y → Z) (n : ℕ)
      (child : ∀ b, ValueProtocol (F b) n) :
      ValueProtocol (fun x y => F (q x) x y) (n + 1)
  | bob (q : Y → Bool) (F : Bool → X → Y → Z) (n : ℕ)
      (child : ∀ b, ValueProtocol (F b) n) :
      ValueProtocol (fun x y => F (q y) x y) (n + 1)

variable [Fintype G]

def complexCoeff (f : G → ℂ) (s : AddChar G ℂ) : ℂ :=
  (∑ x, f x * conj (s x)) / Fintype.card G

def complexSparsity (f : G → ℂ) : ℕ :=
  (Finset.univ.filter fun s => complexCoeff f s ≠ 0).card

def complexMatrix (f : G → ℂ) : Matrix G G ℂ :=
  Matrix.of fun x y => f (x + y)

/-- The bound includes the identically zero function. -/
def FiniteRangeSubpower : Prop :=
  ∀ (b : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℂ),
      (Finset.univ.image f).card ≤ b →
      ∃ k : ℕ, ValueTree f k ∧ (k : ℝ) ≤ C * (1 + (complexSparsity f : ℝ)) ^ ε ∧
        ValueProtocol (fun x y => f (x + y)) (2 * k) ∧
        ((2 * k : ℕ) : ℝ) ≤ 2 * C * (1 + ((complexMatrix f).rank : ℝ)) ^ ε

end LogRank
