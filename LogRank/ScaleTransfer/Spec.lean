module

public import LogRank.CubeJets.Norm
public import LogRank.PowersEntropy.Diminishing
public import Mathlib.Analysis.Complex.Basic

/-!
# Scalar regularity and fixing one input in a product test

All vectors in the data are real. Complex products occur in the conclusion,
where the norms of the real observations are evaluated on their complexifications.
The same law is used for the scalar and mixed tests in the regularity statement.
-/

@[expose] public section
noncomputable section

namespace LogRank.ScaleTransfer

open Entropy PowersEntropy SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix

variable {X U V I : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype I]

/-- Operator bound in the Euclidean norms. -/
def Bound (A : Matrix V U ℝ) (R : ℝ) : Prop :=
  ∀ v, vnorm (A *ᵥ v) ≤ R * vnorm v

/-- Euclidean norm on complex coordinate families. -/
def cnorm (v : V → ℂ) : ℝ := √(∑ i, ‖v i‖ ^ 2)

/-- Finite list of real linear observations of a common input. -/
structure Gauge (U : Type) where
  J : Type
  [fin : Fintype J]
  E : J → Type
  [ran : ∀ j, Fintype (E j)]
  B : ∀ j, Matrix (E j) U ℝ

attribute [instance] Gauge.fin Gauge.ran

namespace Gauge

def adm (N : Gauge U) (u : U → ℝ) : Prop :=
  vnorm u ≤ 1 ∧ ∀ j, vnorm (N.B j *ᵥ u) ≤ 1

def admC (N : Gauge U) (u : U → ℂ) : Prop :=
  cnorm u ≤ 1 ∧ ∀ j, cnorm ((N.B j).map Complex.ofReal *ᵥ u) ≤ 1

def cost (N : Gauge U) (R h : ℝ) : Prop :=
  log (2 + (Fintype.card N.J : ℝ)) ≤ h ∧ ∀ j, Bound (N.B j) R

end Gauge

/-- Rank-one arrays, including the empty product. -/
def product {W : I → Type} {𝕜 : Type} [CommMonoid 𝕜] (w : ∀ i, W i → 𝕜) :
    (∀ i, W i) → 𝕜 := fun z => ∏ i, w i (z i)

/-- Absolute value of the complex pairing against a real vector. -/
def overlap (w : V → ℂ) (z : V → ℝ) : ℝ := ‖∑ i, w i * (z i : ℂ)‖

/-- The transfer assertion for real data. The threshold loses an arbitrarily
small power of the ratio of the signal to the operator bound. -/
def Transfer (c C : ℝ) (L : ℕ) : Prop :=
  ∀ {X V U I : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I]
    {W : I → Type} [∀ i, Fintype (W i)]
    {K D R e ξ τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < ξ → ξ ≤ 1 → 0 < τ → τ ≤ 1 →
    (2 + D + Fintype.card I + 1/e + 1/ξ + log (2*R/τ))^L ≤ log K →
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card (∀ i, W i) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (A : Matrix (∀ i, W i) (V × U) ℝ)
      (N : Gauge U) (M : Gauge (∀ i, W i)) (v : X → V → ℝ)
      (y : X → U → ℝ) (w : X → ∀ i, W i → ℝ),
      Bound A R → N.cost R (K^(c*e)) → M.cost R (K^(c*e)) →
      (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (y x) ∧ M.adm (product (w x)) ∧
        τ ≤ |product (w x) ⬝ᵥ (A *ᵥ prodVec (v x) (y x))|) →
      ∃ y' : U → ℝ, N.adm y' ∧
        exp (-(K^(e/3))) < μ.prob (fun x => ∃ w' : ∀ i, W i → ℂ,
          M.admC (product w') ∧
          τ * (τ/R)^ξ * exp (-C*(D+1)*(1+1/ξ)/e) <
            overlap (product w') (A *ᵥ prodVec (v x) y'))

/-- Unconstrained Hilbert output, with no loss of a power of τ/R. -/
def LinearTransfer (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X V U W : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype W]
    {K D R e τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < τ → τ ≤ 1 →
    (2 + D + 1/e + log (2*R/τ))^L ≤ log K →
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card W : ℝ) ≤ K^D →
    ∀ (μ : Law X) (A : Matrix W (V × U) ℝ) (v : X → V → ℝ) (y : X → U → ℝ),
      Bound A R →
      (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ vnorm (y x) ≤ 1 ∧
        τ ≤ vnorm (A *ᵥ prodVec (v x) (y x))) →
      ∃ y' : U → ℝ, vnorm y' ≤ 1 ∧ exp (-(K^(e/3))) <
        μ.prob (fun x => τ * exp (-C*(D+1)/e) < vnorm (A *ᵥ prodVec (v x) y'))

/-- Cost measured by a pointwise bound on the likelihood ratio. -/
def Change (μ ν : Law X) (b : ℝ) : Prop := ∀ x, ν x ≤ exp b * μ x

/-- Concentration about the mean, for every positive threshold. -/
def Tails (μ : Law X) (K a : ℝ) (f : X → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → μ.prob (fun x => t < |f x - μ.E f|) ≤ 2 * exp (-(K^a) * t^2)

def Mixed (μ : Law X) (K a : ℝ) (u : X → U → ℝ) (v : X → V → ℝ) : Prop :=
  ∀ B : Matrix U V ℝ, Small B → Tails μ K a (fun x => u x ⬝ᵥ (B *ᵥ v x))

def Scalar (μ : Law X) (K a : ℝ) (v : X → V → ℝ) : Prop :=
  ∀ B : Mat V, Small B → Tails μ K a (fun x => quad B (v x))

/-- Simultaneous scalar and mixed concentration, including linear observations. -/
def Regularization (L : ℕ) : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    {K d a b : ℝ}, 2 ≤ K → 1 ≤ d → 0 < a → a < b → b ≤ 1 →
    (2 + log (2 + (Fintype.card I : ℝ)) + log (2*d) + 1/(b-a))^L ≤ log K →
    (∀ i, (Fintype.card (V i) : ℝ) ≤ K^d) →
    ∀ (μ : Law X) (v : ∀ i, X → V i → ℝ),
      (∀ i x, 0 < μ x → vnorm (v i x) ≤ 2) →
      ∃ ν : Law X, Change μ ν (K^b) ∧ (∀ i, Scalar ν K a (v i)) ∧
        (∀ i j, Mixed ν K a (v i) (v j)) ∧
        ∀ i, Mixed ν K a (v i) (fun _ (_ : Unit) => 1)

end LogRank.ScaleTransfer
