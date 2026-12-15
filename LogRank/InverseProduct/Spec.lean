module
public import LogRank.InverseProduct.Local

/-! Communication for all finite inverse semigroups, relative to maximal groups. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


/-- Full sign matrix, including all semigroup elements on each side. -/
def table {S : Type} [Semigroup S] (f : S → Bool) : Matrix S S ℝ :=
  Matrix.of fun x y => sign (f (x*y))

/-- The centered functions actually evaluated in the endpoint protocol.
Each side owns a single input in the same maximal group. -/
def PointBudget {S : Type} [Semigroup S] [StarMul S] (f : S → Bool) (C : ℕ) : Prop :=
  ∀ (e c : Idem S) (u w : S),
    Protocol (fun g h : MaxGroup e => f (u * g.val * c.val * h.val * w)) C

def PointReduction : Prop :=
  ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S] (f : S → Bool) (C : ℕ),
    PointBudget f C →
      Protocol (fun x y => f (x*y)) (10^81 * (C+1) * (Nat.clog 2 (4+(table f).rank))^25)

/-- A uniform encoding on the original table and on the auxiliary group tables. -/
def encoded {S : Type} [Semigroup S] (a : Bool → ℝ) (f : S → Bool) : Matrix S S ℝ :=
  Matrix.of fun x y => a (f (x*y))

def EncodedReduction : Prop :=
  ∀ (a : Bool → ℝ), Function.Injective a →
    ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S] (f : S → Bool) (C : ℕ),
    let r := (encoded a f).rank
    (∀ (e : Idem S) (φ : MaxGroup e × MaxGroup e → Bool),
      (encoded a φ).rank ≤ r^3 → Protocol (fun x y => φ (x*y)) C) →
      Protocol (fun x y => f (x*y)) (10^81 * (C+1) * (Nat.clog 2 (5+r))^25)

/-- At every idempotent, bound the costs of full product tables on the
direct square of its maximal subgroup, only up to the stated rank. -/
def GroupBudget (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
    (r C : ℕ) : Prop :=
  ∀ (e : Idem S) (φ : MaxGroup e × MaxGroup e → Bool),
    (productMatrix φ).rank ≤ r → Protocol (fun x y => φ (x*y)) C

/-- Three changes of input owner in the auxiliary matrix give the cube. -/
def Reduction : Prop :=
  ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S] (f : S → Bool) (C : ℕ),
    let r := (table f).rank
    GroupBudget S ((r+2)^3) C →
      Protocol (fun x y => f (x*y)) (10^81 * (C+1) * (Nat.clog 2 (4+r))^25)

/-- Restricting the conjugacy orbits of idempotents allows protocols
on the individual maximal groups at the original rank. -/
def OrbitReduction : Prop :=
  ∀ (a : Bool → ℝ), Function.Injective a →
    ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
      (f : S → Bool) (b C : ℕ),
    let r := (encoded a f).rank
    (∀ e c : Idem S, (univ.image (fun g : MaxGroup e => g.val * c.val * star g.val)).card ≤ 2^b) →
    (∀ (e : Idem S) (φ : MaxGroup e → Bool),
      (encoded a φ).rank ≤ r → Protocol (fun x y => φ (x*y)) C) →
      Protocol (fun x y => f (x*y)) (10^81 * (C+b+1) * (Nat.clog 2 (5+r))^25)

def CentralReduction : Prop :=
  ∀ (a : Bool → ℝ), Function.Injective a →
    ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
      (f : S → Bool) (C : ℕ),
    let r := (encoded a f).rank
    (∀ (c : Idem S) (x : S), c.val * x = x * c.val) →
    (∀ (e : Idem S) (φ : MaxGroup e → Bool),
      (encoded a φ).rank ≤ r → Protocol (fun x y => φ (x*y)) C) →
      Protocol (fun x y => f (x*y)) (10^81 * (C+1) * (Nat.clog 2 (5+r))^25)

def Bounded : Prop :=
  ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S] (b : ℕ),
    (∀ e : Idem S, Fintype.card (MaxGroup e) ≤ 2^b) →
    ∀ f : S → Bool, Protocol (fun x y => f (x*y))
      (10^81 * (2*b+1) * (Nat.clog 2 (4+(table f).rank))^25)

def Aperiodic : Prop :=
  ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S],
    (∀ e : Idem S, Subsingleton (MaxGroup e)) →
    ∀ f : S → Bool, Protocol (fun x y => f (x*y))
      (10^81 * (Nat.clog 2 (4+(table f).rank))^25)

def GroupPolylog : Prop :=
  ∃ B k : ℕ, ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
    Protocol (fun x y => f (x*y)) (B * (Nat.clog 2 (2+(productMatrix f).rank))^k)

def InversePolylog : Prop :=
  ∃ B k : ℕ, ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S] (f : S → Bool),
    Protocol (fun x y => f (x*y)) (B * (Nat.clog 2 (2+(table f).rank))^k)

def Stretched : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
    (f : S → Bool), ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
    (k:ℝ) ≤ Real.exp (A * Real.log (2+((table f).rank:ℝ))^(2/3:ℝ))

end LogRank.InverseProduct
