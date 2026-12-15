module
public import LogRank.PowersSpec

/-!
# Tensor estimates with arbitrary injective real encodings

All matrix ranks in these statements are for the original encoding,
including the ranks in the hereditary hypotheses on submatrices.
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersEncoding
open PowersRank Powers Fractional Matrix Real Finset
open scoped Classical Matrix

def PowerBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g →
    ∀ (f : X → Y → Bool) (m : ℕ), let M := Matrix.of fun x y => g (f x y)
    let R := M.rank
    let b := degree M m
    2 ≤ R → 1 ≤ m → ∃ n : ℕ, Protocol f n ∧
      (n:ℝ) ≤ C * ((2*(m:ℝ))^C * (b:ℝ)^(1/(3*(m:ℝ))) * log (2*(R:ℝ))^7 +
        exp (C*√(log (2*(R:ℝ))*log (2*(m:ℝ)))))

def FixedPowerBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g →
    ∀ (f : X → Y → Bool) (m : ℕ), let M := Matrix.of fun x y => g (f x y)
    let R := M.rank
    let b := degree M m
    2 ≤ R → 1 ≤ m → ∃ n : ℕ, Protocol f n ∧
      (n:ℝ) ≤ (2*(m:ℝ))^(C*m) * (b:ℝ)^(1/(3*(m:ℝ))) * log (2*(R:ℝ))^7

def HereditaryPower : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ s₀ : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g →
    ∀ f : X → Y → Bool, let M := Matrix.of fun x y => g (f x y)
    let R := M.rank
    1 ≤ R → Hereditary M m s₀ (fun s => (s:ℝ)^((m:ℝ)-ε)) →
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ exp (C * √(log (2*(R:ℝ))))

/-- Uniform small-o growth implies this hypothesis for every α > 0
once the threshold s₀ is chosen. The density δ is independent of s₀
and of the matrix. -/
def HereditarySubpower : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ α : ℝ, 0 < α → ∃ δ : ℝ, 0 < δ ∧
    ∀ s₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g →
    ∀ f : X → Y → Bool, let M := Matrix.of fun x y => g (f x y)
    let R := M.rank
    1 ≤ R → Hereditary M m s₀ (fun s => δ*(s:ℝ)^m) →
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C*(R:ℝ)^α

end LogRank.PowersEncoding
