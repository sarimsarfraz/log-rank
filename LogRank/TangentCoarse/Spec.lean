module
public import LogRank.TangentQuantum.Spec

/-!
# Reusable tangent tests

A field Z is selected before the caller names additional fields for a
trial. The density budget on each trial is measured from the same law ν.
The preparation of its program and its extra regularization are included
in the conclusion of Trial.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]

def rate : ℝ := 1/500
def ratio (D : ℝ) : ℝ := 2+D/rate
def levels (D : ℝ) : ℕ := 10 + ⌈log (100*ratio D) / log 2⌉₊
def size (K D δ : ℝ) : ℝ := D + log (2+log K) + log (2/δ)
def work (K D δ σ m ε : ℝ) : ℝ := size K D δ + log m + 1/σ + log (2/ε)
def gain (K D δ : ℝ) (B : ℕ) : ℝ := exp (-(size K D δ ^ B))

def Trial (ν : Law X) (y : X → Y → ℝ) (Z : X → U × Y → ℝ)
    (K D δ σ a C : ℝ) (m L B H : ℕ) : Prop :=
  ∀ (ρ : Law X), Change ν ρ (K^(a-17*σ)) →
    ∀ {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
      (f : ∀ i, X → V i → ℝ) (ε : ℝ),
    (Fintype.card I : ℝ) ≤ 10^8*(D+1)^2 →
    (∀ i, (Fintype.card (V i) : ℝ) ≤ K^D) → (∀ i, Bdd ρ (f i) 1) →
    0 < ε → ε ≤ 1 → work K D δ σ m ε ^ H ≤ log K →
    ∃ (η : Law X) (P : Type) (_ : Fintype P) (v : Signal η U) (p : Signal η P)
      (W : Matrix (X × U) X ℝ) (b T ε' : ℝ),
      Change ρ η (K^(2*rate)) ∧
      1 ≤ b ∧ b ≤ (2+D)^B ∧ b^1000 ≤ (m:ℝ) ∧ 1 ≤ T ∧
      exp (-(work K D δ σ m ε ^ H)) ≤ ε' ∧ ε' ≤ ε ∧
      Estimates v p W K (5*D) rate b m T ε' C L ∧
      Named η p.v y b ∧ (∀ i, Named η p.v (f i) b) ∧
      gain K D δ B ≤ η.E (fun x => Z x ⬝ᵥ action W y x)

def Test (ν : Law X) (y : X → Y → ℝ) (Z : X → U × Y → ℝ)
    (K D α δ σ a C : ℝ) (m₀ m L B H : ℕ) : Prop :=
  α-12*(levels D:ℝ)*σ ≤ a ∧ a ≤ α ∧
  K^rate ≤ (Fintype.card U:ℝ) ∧ (Fintype.card U:ℝ) ≤ K^D ∧
  m₀ ≤ m ∧ (m:ℝ) ≤ (m₀:ℝ)^(ratio D ^ B) ∧
  Bdd ν Z 1 ∧ Scalar ν K (a-14*σ) Z ∧
  Trial ν y Z K D δ σ a C m L B H

def Search (C : ℝ) (L B H : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X} (y : X → Y → ℝ)
      {K D α δ σ : ℝ} {m₀ : ℕ},
    2 ≤ K → 2 ≤ D → 0.11 ≤ α → α ≤ 0.20 →
    0 < δ → δ ≤ 1/4 → 0 < σ → σ ≤ 1/(10^4*((levels D:ℝ)+1)) →
    1 ≤ m₀ → size K D δ ^ H ≤ log m₀ →
    (size K D δ + log m₀ + 1/σ)^H ≤ log K →
    (Fintype.card Y:ℝ) ≤ K^D → Bdd μ y 1 → Scalar μ K α y →
    Mixed μ K α y (fun _ (_ : Unit) => 1) →
    δ^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2) →
    ∃ (ν : Law X) (a : ℝ) (U : Type) (_ : Fintype U) (m : ℕ) (Z : X → U × Y → ℝ),
      Change μ ν (K^(α-σ)) ∧ Test ν y Z K D α δ σ a C m₀ m L B H

end LogRank.TangentCoarse

