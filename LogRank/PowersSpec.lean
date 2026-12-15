module
public import LogRank.PowersRank.Spec
public import LogRank.PowersPeel.Spec

/-!
# Tensor powers of the rows or columns of a real matrix

The x,y entry of the communication matrix is g (f x y). An injective
encoding with values in {-1,0,1} allows signs and zero-one inputs.
See PowersRank.Spec for the product matrix whose rank is the dimension
of the tensor span. Logarithms are natural, costs are in bits.
-/
@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy PowersRank Fractional Real Finset Matrix
open scoped Classical

/-- U is log K in the rank reduction theorem. No measurement, entropy,
regularity or tensor growth assumption is imposed on the input matrix. -/
def RankReduction : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (p : Law X) (m : ℕ) (U : ℝ),
    let R := M.rank
    (∀ x y, M x y = -1 ∨ M x y = 0 ∨ M x y = 1) →
    16 ≤ R → 1000 ≤ U → U ≤ log (R:ℝ) → 2 ≤ m → log (m:ℝ) ≤ U/128 →
    (∃ S : Finset X, exp (-100*exp U*log (R:ℝ)) ≤ p.prob (· ∈ S) ∧
      2 * rankOn M S univ ≤ R) ∨
    (let loss := m * log (R:ℝ) - log ((rowPower M m).rank:ℝ)
     let d := log (R:ℝ) / U
     min loss (U/8) ≤ 100*m*d*log (2*(m:ℝ)) ∧
     loss ≤ 10^6*m*d^2*log (2*(m:ℝ)))

/-- The independent general communication bound used at terminal
rectangles in the nonhereditary theorem. -/
def CubeRoot : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → (∀ b, g b = -1 ∨ g b = 0 ∨ g b = 1) →
    ∀ f : X → Y → Bool, let r := (Matrix.of fun x y => g (f x y)).rank
    1 ≤ r → ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C * (r:ℝ)^(1/3:ℝ) * log (2*(r:ℝ))^7

def PowerBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → (∀ b, g b = -1 ∨ g b = 0 ∨ g b = 1) →
    ∀ (f : X → Y → Bool) (m : ℕ), let M := Matrix.of fun x y => g (f x y)
    let R := M.rank
    let b := degree M m
    2 ≤ R → 1 ≤ m → ∃ n : ℕ, Protocol f n ∧
      (n:ℝ) ≤ C * ((2*(m:ℝ))^C * (b:ℝ)^(1/(3*(m:ℝ))) * log (2*(R:ℝ))^7 +
        exp (C*√(log (2*(R:ℝ))*log (2*(m:ℝ)))))

def FixedPowerBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → (∀ b, g b = -1 ∨ g b = 0 ∨ g b = 1) →
    ∀ (f : X → Y → Bool) (m : ℕ), let M := Matrix.of fun x y => g (f x y)
    let R := M.rank
    let b := degree M m
    2 ≤ R → 1 ≤ m → ∃ n : ℕ, Protocol f n ∧
      (n:ℝ) ≤ (2*(m:ℝ))^(C*m) * (b:ℝ)^(1/(3*(m:ℝ))) * log (2*(R:ℝ))^7

/-- The cheaper side may change on every submatrix. -/
def Hereditary {X Y : Type} (M : Matrix X Y ℝ) (m s₀ : ℕ) (bound : ℕ → ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y), let s := rankOn M S T
    s₀ ≤ s → (degree (M.submatrix (fun x : S => x.val) (fun y : T => y.val)) m : ℝ) ≤ bound s

def HereditaryPower : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ s₀ : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → (∀ b, g b = -1 ∨ g b = 0 ∨ g b = 1) →
    ∀ f : X → Y → Bool, let M := Matrix.of fun x y => g (f x y)
    let R := M.rank
    2 ≤ R → Hereditary M m s₀ (fun s => (s:ℝ)^((m:ℝ)-ε)) →
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ exp (C * √(log (2*(R:ℝ))))

/-- Uniform small-o growth implies this hypothesis for every α > 0
once the threshold s₀ is chosen. The density δ is independent of s₀
and of the matrix. -/
def HereditarySubpower : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ α : ℝ, 0 < α → ∃ δ : ℝ, 0 < δ ∧
    ∀ s₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → (∀ b, g b = -1 ∨ g b = 0 ∨ g b = 1) →
    ∀ f : X → Y → Bool, let M := Matrix.of fun x y => g (f x y)
    let R := M.rank
    2 ≤ R → Hereditary M m s₀ (fun s => δ*(s:ℝ)^m) →
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C*(R:ℝ)^α

end LogRank.Powers
