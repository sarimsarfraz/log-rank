module
public import LogRank.TangentArity.Form
public import LogRank.TangentArity.JetBound

/-! Fixed test bounds for expansion of a complex input into two orthogonal pieces. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

open Transport

def principal (S Z : ℝ) (t r : ℕ) := Z * (S^1000)^r / S^(2*t)

def extra (t : ℕ) : ℝ := if t ≤ 1 then 11 else 0

def Initial (f : (A → I) → ℂ) [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (p : ℕ) (S Z : ℝ) (y z : I → ℂ) : Prop :=
  ∀ T R : Finset A, Disjoint T R → T.card < p → R.card < p →
    ∀ w : Words I R → ℂ, cnorm w ≤ 1 →
      ‖form f T R z w (word y)‖ ≤ principal S Z T.card R.card + extra T.card

def Remainder (f : (A → I) → ℂ) [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (p : ℕ) (S Z : ℝ) (z : I → ℂ) : Prop :=
  ∀ T : Finset A, T.card = p →
    ∀ w : Words I Tᶜ → ℂ, cnorm w ≤ 1 →
      ‖form f T Tᶜ z w (fun _ => 1)‖ ≤ Z / S^(2*T.card)

def Expand : Prop :=
  ∀ {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {p : ℕ} {S Z a b : ℝ} {f : (A → I) → ℂ} {x y z : I → ℂ},
    2 ≤ p → 1000 ≤ S → 1 ≤ Z → (Fintype.card A:ℝ) ≤ S →
    cnorm x ≤ 1 → cnorm y ≤ 1 → cnorm z ≤ 1 →
    0 ≤ a → 0 ≤ b → a^2+b^2 ≤ 1 → x = (a:ℂ) • y + (b:ℂ) • z →
    Initial f p S Z y z → Remainder f p S Z z →
    ∀ R : Finset A, R.card < p → ∀ w : Words I R → ℂ, cnorm w ≤ 1 →
      ‖jet f R x ⬝ᵥ w‖ ≤ 10^4*√S*Z^2*(S^1000)^R.card

end LogRank.TangentArity.Cut
