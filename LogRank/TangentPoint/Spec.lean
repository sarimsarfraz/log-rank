module
public import LogRank.TangentBudget.Margins

/-! Simultaneous inequalities on a single restricted trial law. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentPoint
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower TangentBudget
open TangentCoarse (rate Trial gain)
open scoped Classical Matrix Kronecker ComplexOrder

variable {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

def Approx (p : Plan) (K : ℝ) (ν : Law X) (W : Matrix (X × U) X ℝ) (f : X → V → ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (M : Matrix (U × V) A ℝ),
    (p.N:ℝ)*p.T*Fintype.card A ≤ K^(-rate)*(K^(rate/2) * Fintype.card V) ∧
    Mᵀ * M = 1 ∧
    ∀ x, 0 < ν x → vnorm (action W f x) ≤ p.G ∧
      vnorm (action W f x - M *ᵥ (Mᵀ *ᵥ action W f x)) ≤ p.G * p.ε

/-- Retain the relative estimate after an arbitrary contraction of the test coordinates. -/
def Growth (p : Plan) (η : Law X) (W : Matrix (X × U) X ℝ) (y : X → Y → ℝ) : Prop :=
  ∀ M : Mat Y, Small M →
    rms η (action W (fun t => M *ᵥ y t)) ≤ p.G₀ * rms η (fun t => M *ᵥ y t) + p.ε

def Pointwise : Prop :=
  ∀ {X Y U V I : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype I]
      {E : I → Type} [∀ i, Fintype (E i)]
      {p : Plan} {K C₀ C a : ℝ} {D L₀ L B H J m : ℕ}
      {ν ρ : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ},
    Checks p K C₀ C D L₀ L B H J → 2 ≤ K → p.possible B m →
    K^rate ≤ (Fintype.card U:ℝ) →
    Trial ν y Z K p.D₀ p.δ p.σ a C m L B H → Change ν ρ (K^(a-17*p.σ)) →
    (Fintype.card Y:ℝ) ≤ K^p.D₀ → Bdd ρ y 1 →
    ∀ (f : ∀ i, X → E i → ℝ) (g : X → V → ℝ) (z : Matrix (X × U) X ℝ → X → ℝ),
    (Fintype.card I:ℝ) ≤ 4*((p.n:ℝ)+1) →
    (∀ i, (Fintype.card (E i):ℝ) ≤ K^p.D₀) → (∀ i, Bdd ρ (f i) 1) →
    (Fintype.card V:ℝ) ≤ K^p.D₀ → Bdd ρ g 1 →
    (∀ (η : Law X) (W : Matrix (X × U) X ℝ),
      Change ρ η (K^(2*rate)) → (∀ x i t, ρ t = 0 → W (x,i) t = 0) →
      gain K p.D₀ p.δ B ≤ η.E (fun x => Z x ⬝ᵥ action W y x) →
      rms η (action W y) ≤ 3*p.G₀/2 → Growth p η W y →
      3*p.w ≤ η.E (z W) ∧ η.E (fun x => z W x ^ 2) ≤ (3*p.G₀)^2) →
    ∃ (τ : Law X) (W : Matrix (X × U) X ℝ),
      Change ρ τ (p.toll K) ∧ (∀ x i t, ρ t = 0 → W (x,i) t = 0) ∧
      (∀ x, 0 < τ x → p.w ≤ z W x ∧ vnorm (action W y x) ≤ p.G/2 ∧
        vnorm (leibniz W g g x) ≤ p.G * (m:ℝ)^(-0.225:ℝ)) ∧
      ∀ i, Approx p K τ W (f i)

end LogRank.TangentPoint
