module
public import LogRank.Fractional.Matching.Public

/-!
# Protocol conversion for rank reductions on either side

The encoding may have a zero value. The second reduction parameter
B is a bit budget, paid only once. Rank and density are always measured
on the current public rectangle.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersPeel
open Real Fractional
open scoped Classical

variable {X Y : Type}

def rk (g : Bool → ℝ) (f : X → Y → Bool) (S : Finset X) (T : Finset Y) :=
  rankOn (Matrix.of fun x y => g (f x y)) S T

def Choice (g : Bool → ℝ) (f : X → Y → Bool) (S : Finset X) (T : Finset Y)
    (A : ℝ) (B : ℕ) : Prop :=
  On f S T B ∨
  (∃ U ⊆ S, exp (-A) * S.card ≤ (U.card:ℝ) ∧ 2 * rk g f U T ≤ rk g f S T) ∨
  (∃ W ⊆ T, exp (-A) * T.card ≤ (W.card:ℝ) ∧ 2 * rk g f S W ≤ rk g f S T)

def Direct : Prop :=
  ∀ {X Y : Type} (g : Bool → ℝ), Function.Injective g →
    ∀ (f : X → Y → Bool) (S : Finset X) (T : Finset Y), On f S T (rk g f S T + 1)

def Peel : Prop :=
  ∀ {X Y : Type} (g : Bool → ℝ), Function.Injective g →
    ∀ (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (R : ℕ) (A : ℝ) (B : ℕ),
    1 ≤ R → rk g f S T ≤ R → 0 ≤ A →
    (∀ U ⊆ S, ∀ W ⊆ T, R < 2 * rk g f U W → Choice g f U W A B) →
    (∀ U ⊆ S, ∀ W ⊆ T, 2 * rk g f U W ≤ R → On f U W B) →
    ∃ n : ℕ, On f S T n ∧ (n:ℝ) ≤ B + 20 * (1 + A + log (2*(R:ℝ)))

def Iterate : Prop :=
  ∀ {X Y : Type} (g : Bool → ℝ), Function.Injective g →
    ∀ (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (R : ℕ) (A : ℝ) (B : ℕ),
    1 ≤ R → rk g f S T ≤ R → 0 ≤ A →
    (∀ U ⊆ S, ∀ W ⊆ T, 2 ≤ rk g f U W → Choice g f U W A B) →
    ∃ n : ℕ, On f S T n ∧
      (n:ℝ) ≤ B + 100 * (1 + A + log (2*(R:ℝ))) * (1 + log (2*(R:ℝ)))

end LogRank.PowersPeel
