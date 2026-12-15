module

public import LogRank.ScaleCuts.Spec

/-!
# Transfer with high and low output factors
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

/-- Apply transfer to the joint product while requiring the observation
gauge only on the low product. Both index families may be empty. -/
def Joined (c C : ℝ) (L : ℕ) : Prop :=
  ∀ {X V U I J : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
    {W : J → Type} {S : I → Type} [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]
    {K D R e ξ τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < ξ → ξ ≤ 1 → 0 < τ → τ ≤ 1 →
    (2 + D + Fintype.card I + Fintype.card J + 1/e + 1/ξ + log (2*R/τ))^L ≤ log K →
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card ((∀ j, W j) × (∀ i, S i)) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
      (N : Gauge U) (M : Gauge (∀ i, S i)) (v : X → V → ℝ)
      (u : X → U → ℝ) (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ),
    Bound A R → N.cost R (K^(c*e)) → M.cost R (K^(c*e)) →
    (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x)) ∧
        τ ≤ |prodVec (product (w x)) (product (t x)) ⬝ᵥ (A *ᵥ prodVec (v x) (u x))|) →
    ∃ u' : U → ℝ, N.adm u' ∧
      exp (-(K^(e/3))) < μ.prob (fun x => ∃ (w' : ∀ j, W j → ℂ) (t' : ∀ i, S i → ℂ),
        (∀ j, cnorm (w' j) ≤ 1) ∧ (∀ i, cnorm (t' i) ≤ 1) ∧ M.admC (product t') ∧
          τ * (τ/R)^ξ * exp (-C*(D+1)*(1+1/ξ)/e) <
            overlap (productPair (product w') (product t')) (A *ᵥ prodVec (v x) u'))

end LogRank.ScaleJoin
