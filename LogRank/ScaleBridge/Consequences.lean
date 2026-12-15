module
public import LogRank.ScaleBridge.Groups
public import LogRank.ScaleAsymptotic.Main

/-! The bound for literal matrices and the comparison with every fixed power of log log rank. -/
@[expose] public section
noncomputable section
namespace LogRank
open Matrix Real ScaleAsymptotic
open scoped Classical

theorem scale_zero_one :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
      (∀ x y, M x y = 0 ∨ M x y = 1) →
      (∃ n : ℕ, Protocol (fun x y => decide (M x y = 1)) n ∧
        (n:ℝ) ≤ scaleRate C c M.rank) ∧ MatrixRectangle M (scaleRate C c M.rank) :=
  zero_one scale_bound

theorem scale_sign :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
      (∀ x y, M x y = -1 ∨ M x y = 1) →
      (∃ n : ℕ, Protocol (fun x y => decide (M x y = 1)) n ∧
        (n:ℝ) ≤ scaleRate C c M.rank) ∧ MatrixRectangle M (scaleRate C c M.rank) :=
  sign_bound scale_bound

theorem scale_large_rank :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
      let r := ((Matrix.of fun x y => g (f x y)).rank : ℝ)
      let B := exp (C * log r * exp (-c * √(log (log r))))
      4 ≤ r → (∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ B) ∧ JointRectangle f B :=
  large_rank scale_bound

theorem scale_improvement (A : ℝ) :
    EventuallyBelow (fun r => r^(1 / (log (log r))^A)) :=
  strict scale_bound A

theorem scale_little_o (A : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    EventuallyBelow (fun r => ε * r^(δ / (log (log r))^A)) :=
  little_o_with scale_bound A hε hδ

end LogRank
