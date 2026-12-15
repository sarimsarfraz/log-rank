module
public import LogRank.RangeSpec
public import LogRank.ProductSpec

/-!
# Bit encodings for finite output alphabets

The alphabet bound b is an upper bound on the number of values attained.
For b = 1 no bits or queries are necessary. The rank is always that of
the full unrecoded matrix over its original field.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real Finset
open scoped Classical

inductive ValueParityTree {G Z : Type} [AddCommGroup G] : (G → Z) → ℕ → Prop
  | leaf (z : Z) (n : ℕ) : ValueParityTree (fun _ => z) n
  | ask (q : G →+ ZMod 2) (F : ZMod 2 → G → Z) (n : ℕ)
      (child : ∀ b, ValueParityTree (F b) n) :
      ValueParityTree (fun x => F (q x) x) (n+1)

def recodedRank (b r : ℕ) := Nat.choose (r + (b-1)) (b-1)

def alphabetCost (C : ℝ) (b r : ℕ) :=
  (Nat.clog 2 b:ℝ) * exp (C * log (2*(recodedRank b r:ℝ))^(2/3:ℝ))

def XorAlphabetTwoThirds : Prop :=
  ∀ (b n : ℕ) (f : Cube n → ℝ), (univ.image f).card ≤ b →
    ∃ k : ℕ, ValueParityTree f k ∧
      (k:ℝ) ≤ alphabetCost (10^17) b (Matrix.of fun x y => f (x+y)).rank

def XorAlphabetLifting : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (b n : ℕ) (f : Cube n → ℝ) (D : ℕ),
    (univ.image f).card ≤ b → ValueProtocol (fun x y => f (x+y)) D →
    ∃ k : ℕ, ValueParityTree f k ∧
      (k:ℝ) ≤ (Nat.clog 2 b:ℝ) * (C * ((D:ℝ)+1) *
        log (2*(recodedRank b (Matrix.of fun x y => f (x+y)).rank:ℝ))^4)

def AbelianAlphabetTwoThirds : Prop :=
  ∀ (b : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℂ),
    (univ.image f).card ≤ b →
    ∃ k : ℕ, ValueTree f k ∧ (k:ℝ) ≤ alphabetCost (10^17) b (complexSparsity f) ∧
      ValueProtocol (fun x y => f (x+y)) (2*k) ∧
      ((2*k:ℕ):ℝ) ≤ 2 * alphabetCost (10^17) b (complexMatrix f).rank

def GroupAlphabet (P : GroupProperty) (C : ℝ) : Prop :=
  ∀ (b : ℕ) (G : Type) [Group G] [Fintype G], P G →
    ∀ f : G → ℂ, (univ.image f).card ≤ b →
      ∃ k : ℕ, ValueProtocol (fun x y => f (x*y)) k ∧
        (k:ℝ) ≤ alphabetCost C b (Matrix.of fun x y => f (x*y)).rank

def RealGroupAlphabet (P : GroupProperty) (C : ℝ) : Prop :=
  ∀ (b : ℕ) (G : Type) [Group G] [Fintype G], P G →
    ∀ f : G → ℝ, (univ.image f).card ≤ b →
      ∃ k : ℕ, ValueProtocol (fun x y => f (x*y)) k ∧
        (k:ℝ) ≤ alphabetCost C b (Matrix.of fun x y => f (x*y)).rank

def AllGroupAlphabets : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ GroupAlphabet (fun _ _ => True) C ∧
    RealGroupAlphabet (fun _ _ => True) C

end LogRank
