module
public import LogRank.CompositionSpec
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Coset reductions with no dependence on the number of direct factors

Only representations of degree at most the input rank enter the tests.
The index is measured separately in each group. The subgroups in a tower
need not be normal.
-/
@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open Real
open scoped Classical Matrix

variable {G : Type} [Group G]

/-- The only endomorphisms commuting with the action are scalars. -/
def Irreducible {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) : Prop :=
  ∀ M, (∀ g, ρ g * M = M * ρ g) → ∃ z : ℂ, M = z • (1 : Matrix ι ι ℂ)

/-- A single coset step. The hypothesis is void if the group has no nontrivial
irreducible representation of degree at most r. -/
def IndexBound (H : Subgroup G) (r c : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], Fintype.card ι ≤ r →
    ∀ ρ : G →* Matrix ι ι ℂ, (∀ g, ρ g⁻¹ = (ρ g)ᴴ) → Irreducible ρ →
      (∃ g, ρ g ≠ 1) → H.index ≤ (Fintype.card ι)^c

/-- For successive restrictions the index can be charged against a drop of
degree. Test every irreducible constituent σ of the restricted action. -/
def RatioBound (H : Subgroup G) (r c : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], Fintype.card ι ≤ r →
    ∀ ρ : G →* Matrix ι ι ℂ, (∀ g, ρ g⁻¹ = (ρ g)ᴴ) → Irreducible ρ →
      (∃ g, ρ g ≠ 1) →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ]
      (σ : H →* Matrix κ κ ℂ), (∀ h, σ h⁻¹ = (σ h)ᴴ) → Irreducible σ →
    ∀ M : Matrix ι κ ℂ, M ≠ 0 → (∀ h : H, ρ h * M = M * σ h) →
      H.index * (Fintype.card κ)^(c+1) ≤ (Fintype.card ι)^(c+1)

def Single (G : Type) [Group G] (r c : ℕ) (B : ℝ) : Prop :=
  ∃ H : Subgroup G, CompositionBound H B ∧ IndexBound H r c

/-- Start with a group covered by a single step. There is no bound on the
length of the tower. -/
def Tower (G : Type) [Group G] (r c : ℕ) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (K : ℕ → Subgroup G), K n = ⊤ ∧ Single (K 0) r c B ∧
    ∀ i < n, K i ≤ K (i+1) ∧ RatioBound ((K i).subgroupOf (K (i+1))) r c

def Factor (G : Type) [Group G] (r c : ℕ) (B : ℝ) := Single G r c B ∨ Tower G r c B

def cost (r c : ℕ) (B : ℝ) :=
  max (B^5668) (exp (10^23 * (2*(c:ℝ)+1) * log (2*(r:ℝ))^(2/3:ℝ)))

def ProductTwoThirds : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → Type)
    [∀ i, Group (S i)] [∀ i, Fintype (S i)] (c : ℕ) (B : ℝ) (f : (∀ i, S i) → Bool),
    (∀ i, Factor (S i) (productMatrix f).rank c B) →
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧ (k:ℝ) ≤ cost (productMatrix f).rank (c+2) B

/-- This includes split extensions of a direct product by a complement.
Neither injectivity of p nor normality of its image is necessary. -/
def SplitTwoThirds : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (I : Type) [Fintype I] [DecidableEq I]
    (S : I → Type) [∀ i, Group (S i)] [∀ i, Fintype (S i)]
    (p : (∀ i, S i) →* G) (T : Subgroup G), (∀ g : G, ∃ x, ∃ t : T, p x * t = g) →
    ∀ (c : ℕ) (B : ℝ) (f : G → Bool), CompositionBound T B →
    (∀ i, Factor (S i) (productMatrix f).rank c B) →
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧ (k:ℝ) ≤ cost (productMatrix f).rank (c+4) B

end LogRank.CosetCharts
