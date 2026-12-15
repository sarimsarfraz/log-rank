module
public import LogRank.ScaleTransfer.Spec

/-! Correlation after subtracting single-slot pairings. Quantitative interfaces for the model argument. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U I J : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  {W : J → Type} {S : I → Type} [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]

def base : ℝ := 1/10000

def gaugeRate (α : ℝ) := 10^9 * α

def productPair {𝕜 : Type} [Mul 𝕜] (a : V → 𝕜) (b : U → 𝕜) (z : V × U) : 𝕜 :=
  a z.1 * b z.2

def except (j : J) (w : ∀ j, W j → ℝ) :=
  product (fun i : {i : J // i ≠ j} => w i.val)

def mixedWord {𝕜 : Type} [CommMonoid 𝕜] (j : J) (w z : ∀ j, W j → 𝕜) :=
  product (fun i => if i = j then w i else z i)

def discrepancy (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (v : X → V → ℝ) (u : X → U → ℝ) (w : X → ∀ j, W j → ℝ)
    (t : X → ∀ i, S i → ℝ) : ℝ :=
  (μ.E fun x => prodVec (product (w x)) (product (t x)) ⬝ᵥ
    (A *ᵥ prodVec (v x) (u x))) -
  ∑ j, μ.E fun x => μ.E fun y =>
    prodVec (mixedWord j (w x) (w y)) (product (t y)) ⬝ᵥ
      (A *ᵥ prodVec (v x) (u y))

def cmean (μ : Law X) (f : X → V → ℂ) (i : V) : ℂ := ∑ x, (μ x : ℂ) * f x i

def Stable (μ : Law X) (K : ℝ) (f : X → V → ℂ) : Prop :=
  ∀ ν : Law X, Change μ ν (K^(base/32)) →
    cnorm (cmean μ f - cmean ν f) ≤ K^(-(base/128))

def witness (ν : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (v : X → V → ℝ) (u : U → ℝ) (w : X → ∀ j, W j → ℂ)
    (t : X → ∀ i, S i → ℂ) : ℂ :=
  let mw := fun j => cmean ν (fun x => w x j)
  let ms := cmean ν (fun x => product (t x))
  ∑ x, (ν x : ℂ) * ((productPair (product (w x)) (product (t x)) -
    ∑ j, productPair (mixedWord j (w x) mw) ms) ⬝ᵥ
      (fun z => ((A *ᵥ prodVec (v x) u) z : ℂ)))

def Regular (μ : Law X) (K α : ℝ) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ) : Prop :=
  Nonempty J →
    Scalar μ K base v ∧ Scalar μ K base u ∧
    (∀ j, Mixed μ K base v (fun x => w x j)) ∧
    (∀ j, Mixed μ K base u (fun x => prodVec (except j (w x)) (product (t x)))) ∧
    ∃ σ : ℝ, 0 ≤ σ ∧ σ * K^α ≤ 1 ∧ (∀ j, (Fintype.card (W j) : ℝ) * σ ≤ (K^α)^2) ∧
      ∀ z, μ.E (fun x => (v x ⬝ᵥ z)^2) ≤ σ * (z ⬝ᵥ z)

/-- The comparison used at a distinguished occurrence of a residual. -/
def Extract (α C : ℝ) (L : ℕ) : Prop :=
  ∀ {X V U I J : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
    {W : J → Type} {S : I → Type} [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]
    {K D R ξ τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R → 0 < ξ → ξ ≤ 1 → 0 < τ → τ ≤ 1 →
    (2 + D + Fintype.card I + Fintype.card J + 1/ξ + log (2*R/τ))^L ≤ log K →
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card ((∀ j, W j) × (∀ i, S i)) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
      (N : Gauge U) (M : Gauge (∀ i, S i)) (v : X → V → ℝ) (u : X → U → ℝ)
      (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ),
    Bound A R → N.cost R (K^(10*gaugeRate α)) → M.cost R (K^(10*gaugeRate α)) →
    (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x))) →
    Regular μ K α v u w t → τ ≤ |discrepancy μ A v u w t| →
    ∃ (ν : Law X) (u' : U → ℝ) (w' : X → ∀ j, W j → ℂ) (t' : X → ∀ i, S i → ℂ),
      Change μ ν (K^(base/2)) ∧ N.adm u' ∧
      (∀ x, 0 < ν x → (∀ j, cnorm (w' x j) ≤ 1) ∧
        (∀ i, cnorm (t' x i) ≤ 1) ∧ M.admC (product (t' x))) ∧
      (∀ j, Stable ν K (fun x => w' x j)) ∧ Stable ν K (fun x => product (t' x)) ∧
      τ * (τ/R)^ξ * exp (-C*(D + Fintype.card I + Fintype.card J + 1)/ξ) <
        ‖witness ν A v u' w' t'‖

end LogRank.ScaleCuts
