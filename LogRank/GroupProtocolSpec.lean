module

public import LogRank.ProductSpec

/-! From inexpensive constant cosets to communication protocols. -/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank

abbrev GroupInvariant :=
  ℝ → ∀ (G : Type) [Group G] [Fintype G], (G → Bool) → Prop

def Inherited (P : GroupInvariant) : Prop :=
  ∀ (B : ℝ), 1 ≤ B → ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
    P B G f → ∀ (H : Subgroup G) (u v : G), P B H (fun x => f (u * x * v))

def CheapCosets (P : GroupInvariant) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ B : ℝ, 1 ≤ B → ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
      P B G f → ∃ (g : G) (H : Subgroup G), (∀ x : H, f (g * x) = f g) ∧
        (Nat.clog 2 H.index : ℝ) ≤ C * B ^ 2 * ((productMatrix f).rank : ℝ) ^ ε

def GroupProtocolBound (P : GroupInvariant) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ B : ℝ, 1 ≤ B → ∀ (G : Type) [Group G] [Fintype G] (f : G → Bool),
      P B G f → ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
        (k : ℝ) ≤ C * B ^ 2 * ((productMatrix f).rank : ℝ) ^ ε

end LogRank
