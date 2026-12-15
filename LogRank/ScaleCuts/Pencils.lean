module
public import LogRank.ScaleCuts.Spec

/-! Pencil tests and covariance comparisons used in the dimension reduction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


def multiplier (C D a : ℝ) := exp (C*(D+1)/a)

def Cover (C : ℝ) (L : ℕ) : Prop :=
  ∀ {U V Z : Type} [Fintype U] [Fintype V] [Fintype Z]
    {K D R a : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R → 0 < a → a ≤ 1 →
    (2+D+1/a+log (2*R))^L ≤ log K →
    (Fintype.card U : ℝ) ≤ K^D → (Fintype.card V : ℝ) ≤ K^D →
    (Fintype.card Z : ℝ) ≤ K^D →
    ∀ A : Matrix Z (U × V) ℝ, Bound A R →
    ∃ P : Finset (V → ℝ), (P.card : ℝ) ≤ exp (K^a) ∧ (∀ v ∈ P, vnorm v ≤ 1) ∧
      ∀ u : U → ℂ, cnorm u ≤ 1 →
        (∀ v ∈ P, cnorm ((A.map Complex.ofReal) *ᵥ
          productPair u (fun j => (v j : ℂ))) ≤ 4) →
        ∀ v : V → ℂ, cnorm ((A.map Complex.ofReal) *ᵥ productPair u v)
          ≤ multiplier C D a * cnorm v

def Operator (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X U V Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
    {K D R a ε : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R → 0 < a → a ≤ 1 → 0 < ε → ε ≤ 1 →
    (2+D+1/a+log (2*R/ε))^L ≤ log K →
    (Fintype.card U : ℝ) ≤ K^D → (Fintype.card V : ℝ) ≤ K^D →
    (Fintype.card Z : ℝ) ≤ K^D →
    ∀ (μ : Law X) (u : X → U → ℝ) (A : Matrix Z (U × V) ℝ), Bound A R →
      (∀ x, 0 < μ x → vnorm (u x) ≤ 1) → Scalar μ K a u →
      μ.prob (fun x => ∃ v : V → ℝ, (multiplier C D a)^2 *
        (μ.E (fun y => (vnorm (A *ᵥ prodVec (u y) v))^2) + ε^2 * (v ⬝ᵥ v))
        < (vnorm (A *ᵥ prodVec (u x) v))^2) ≤ exp (-(K^(a/2)))

def Relative (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X U V Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
    {K D R a ε : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R → 0 < a → a ≤ 1 → 0 < ε → ε ≤ 1 →
    (2+D+1/a+log (2*R/ε))^L ≤ log K →
    (Fintype.card U : ℝ) ≤ K^D → (Fintype.card V : ℝ) ≤ K^D →
    (Fintype.card Z : ℝ) ≤ K^D →
    ∀ (μ : Law X) (u : X → U → ℝ) (v : X → V → ℝ) (A : Matrix Z (U × V) ℝ),
      Bound A R → (∀ x, 0 < μ x → vnorm (u x) ≤ 1 ∧ vnorm (v x) ≤ 1) →
      Scalar μ K a u →
      μ.E (fun x => (vnorm (A *ᵥ prodVec (u x) (v x)))^2) ≤
        (multiplier C D a)^2 * μ.E (fun x => μ.E fun y =>
          (vnorm (A *ᵥ prodVec (u y) (v x)))^2) + ε^2

def independent {X I : Type} [Fintype X] [Fintype I] {U : I → Type}
    (μ : Law X) (u : X → ∀ i, U i → ℝ) : Mat (∀ i, U i) :=
  Matrix.of fun v w => ∏ i, μ.E fun x => u x i (v i) * u x i (w i)

def Multi (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
    {K D a ε : ℝ}, 2 ≤ K → 1 ≤ D → 0 < a → a ≤ 1 → 0 < ε → ε ≤ 1 →
    (2+D+Fintype.card I+1/a+log (2/ε))^L ≤ log K →
    (Fintype.card (∀ i, U i) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (u : X → ∀ i, U i → ℝ),
      (∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1) →
      (∀ i, Scalar μ K a (fun x => u x i)) →
      ∃ Δ : Mat (∀ i, U i), Δ.PosSemidef ∧ Δ.trace ≤ 2*ε^2 ∧
        Dom (second μ (fun x => product (u x)))
          ((2*(multiplier C D a)^(2*Fintype.card I)) • independent μ u + Δ)

def Estimates (α C : ℝ) (L : ℕ) : Prop :=
  0 < α ∧ gaugeRate α ≤ base/100 ∧ 1 ≤ C ∧ 1 ≤ L ∧
  Extract α C L ∧ Cover C L ∧ Operator C L ∧ Relative C L ∧ Multi C L

end LogRank.ScaleCuts
