module
public import LogRank.InverseProduct.Spec

/-! An equivalent specification on an associative product without any extra operation. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


def Pair {S : Type} [Semigroup S] (x y : S) : Prop := x*y*x = x ∧ y*x*y = y

def UniqueInverse (S : Type) [Semigroup S] : Prop := ∀ x : S, ∃! y : S, Pair x y

def InGroup {S : Type} [Semigroup S] (e x : S) : Prop :=
  x * e = x ∧ e * x = x ∧ ∃ y, x*y = e ∧ y*x = e

def MaxEmbedding {G S : Type} [Group G] [Semigroup S] (i : G → S) : Prop :=
  Function.Injective i ∧ (∀ x y, i (x*y) = i x * i y) ∧
    ∀ x, x ∈ Set.range i ↔ InGroup (i 1) x

def BareReduction : Prop :=
  ∀ (a : Bool → ℝ), Function.Injective a →
    ∀ (S : Type) [Semigroup S] [Fintype S], UniqueInverse S →
      ∀ (f : S → Bool) (C : ℕ), let r := (encoded a f).rank
      (∀ (G : Type) [Group G] [Fintype G] (i : G → S), MaxEmbedding i →
        ∀ φ : G × G → Bool, (encoded a φ).rank ≤ r^3 → Protocol (fun x y => φ (x*y)) C) →
      Protocol (fun x y => f (x*y)) (10^81 * (C+1) * (Nat.clog 2 (5+r))^25)

def BareAperiodic : Prop :=
  ∀ (S : Type) [Semigroup S] [Fintype S], UniqueInverse S →
    (∀ e x : S, e*e = e → InGroup e x → x = e) →
    ∀ f : S → Bool, Protocol (fun x y => f (x*y))
      (10^81 * (Nat.clog 2 (4+(table f).rank))^25)

def BarePolylog : Prop :=
  ∃ B k : ℕ, ∀ (S : Type) [Semigroup S] [Fintype S], UniqueInverse S →
    ∀ f : S → Bool, Protocol (fun x y => f (x*y)) (B * (Nat.clog 2 (2+(table f).rank))^k)

def BareStretched : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (S : Type) [Semigroup S] [Fintype S], UniqueInverse S →
    ∀ f : S → Bool, ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ Real.exp (A * Real.log (2+((table f).rank:ℝ))^(2/3:ℝ))

end LogRank.InverseProduct
