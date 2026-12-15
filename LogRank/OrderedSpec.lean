module
public import Challenge

/-!
# Ordered sums on a finite product domain

Bob computes a private output at each leaf. The transcript is binary.
No real number is transmitted as a unit-cost symbol. A Boolean result
can be announced to Alice in one further bit.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Finset
open scoped Classical

inductive BobProtocol {X Y Z : Type} : (X → Y → Z) → ℕ → Prop
  | leaf (v : Y → Z) (n : ℕ) : BobProtocol (fun _ y => v y) n
  | alice (q : X → Bool) (F : Bool → X → Y → Z) (n : ℕ)
      (child : ∀ b, BobProtocol (F b) n) :
      BobProtocol (fun x y => F (q x) x y) (n+1)
  | bob (q : Y → Bool) (F : Bool → X → Y → Z) (n : ℕ)
      (child : ∀ b, BobProtocol (F b) n) :
      BobProtocol (fun x y => F (q y) x y) (n+1)

namespace Ordered
variable {X Y Z : Type}

/-- Correctness is only required on the public subdomain S × T. -/
def BobOn (f : X → Y → Z) (S : Finset X) (T : Finset Y) (n : ℕ) : Prop :=
  ∃ g, BobProtocol g n ∧ ∀ x ∈ S, ∀ y ∈ T, g x y = f x y

def Column (f : X → Y → Z) (S : Finset X) (T : Finset Y) : Prop :=
  ∃ v : Y → Z, ∀ x ∈ S, ∀ y ∈ T, f x y = v y

def Large (S : Finset X) (T : Finset Y) (U : Finset X) (V : Finset Y) (a : ℕ) : Prop :=
  S.card * T.card ≤ 2^a * (U.card * V.card)

def Hereditary (f : X → Y → Z) (S : Finset X) (T : Finset Y) (a : ℕ) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ T, U.Nonempty → V.Nonempty →
    ∃ A ⊆ U, ∃ B ⊆ V, Large U V A B a ∧ Column f A B

def RectangleProtocol : Prop :=
  ∃ C : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ)
    (S : Finset X) (T : Finset Y) (d a : ℕ), 1 ≤ d →
    (Matrix.of fun (x : S) (y : T) => f x y).rank ≤ 2^d →
    Hereditary f S T a → BobOn f S T (C*d*(a+d))

def FewHeights (s : ℕ → X → Y → ℝ) (S : Finset X) (T : Finset Y) (l r k : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ((Icc l r).image (fun i => s i x y)).card ≤ k

def Steps (s : ℕ → X → Y → ℝ) (m c : ℕ) : Prop :=
  ∀ i < m, BobProtocol (fun x y => s (i+1) x y - s i x y) c

def OrderedSums : Prop :=
  ∃ C : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (m c k : ℕ)
    (s : ℕ → X → Y → ℝ), (∀ x y, s 0 x y = 0) → Steps s m c →
    FewHeights s univ univ 0 m k →
    BobProtocol (s m) ((C*(Nat.clog 2 (2+m)+c)^3)^(k-1))

end Ordered
end LogRank
