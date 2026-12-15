module

public import LogRank.ScaleTransfer.Selected
public import LogRank.ScaleTransfer.Counts
public import LogRank.ScaleTransfer.Linear

/-!
# From selected tuples to one violating tuple

The estimate for the product of the two marginal laws lets us use
a second tuple drawn from the actual support. Consequently every
entry of the violating tuple belongs to the original gauge ball.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}

def feasible (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (β : I → G → ℝ) (α : ℝ) (x : H → ℝ) : Prop :=
  vnorm x ≤ 1 ∧ ∀ i, Pass N C α x (β i)

def ceiling (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ)
    (α : ℝ) (w : ∀ j, W j → ℝ) (h : ℝ) : Prop :=
  ∀ x y, feasible N C β α x → Y.adm y →
    |product w ⬝ᵥ (C *ᵥ prodVec x y)| ≤ h

def Hilbert (N : Gauge (∀ j, W j)) (Y : Gauge G) : Prop :=
  (∀ y, vnorm y ≤ 1 → Y.adm y) ∧
    ∀ z : (∀ j, W j) → ℝ, ∀ r, Tests N (lift z) r ↔ vnorm z ≤ r

structure Candidate (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ)
    (F α Q : ℝ) (p : Fin s → H → ℝ) (y : Fin s → G → ℝ) : Prop where
  first : ∀ l, feasible N C β α (p l)
  second : ∀ l, Y.adm (y l)
  cert : ∃ (w : ∀ j, W j → ℝ) (h : ℝ), N.adm (product w) ∧ Q ≤ h ∧
    2*h/3 ≤ (∑ l, product w ⬝ᵥ (C *ᵥ prodVec (p l) (y l))) / (s:ℝ) ∧
    ceiling N Y C β α w h ∧
    (ceiling N Y C β (α*F) w ((F/gap)*h) ∨ Hilbert N Y)

def Violates (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ) (α : ℝ)
    (p : Fin s → H → ℝ) (y : Fin s → G → ℝ) : Prop :=
  ¬Tests N (lift (∑ l, C *ᵥ prodVec (p l) (y l))) ((s:ℝ)*(100*α))

/-- The input budget allows the ordinary and the interchanged readout. -/
def BundlePrinciple : Prop :=
  ∀ {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J] [Fintype X]
    {W : J → Type} [∀ j, Fintype (W j)] {s T u : ℕ}
    {μ : Law X} {N : Gauge (∀ j, W j)} {Y : Gauge G}
    {C : Matrix (∀ j, W j) (H × G) ℝ} {β : I → G → ℝ}
    {p : X → Fin s → H → ℝ} {y : X → Fin s → G → ℝ}
    {K D f F α Q R L : ℝ},
    2 ≤ K → 1 ≤ D → 0 < f → F^2 ≤ (2:ℝ)^u →
    (T:ℝ)^128 ≤ K^(f/32) →
    (Fintype.card H:ℝ) ≤ K^D → (Fintype.card G:ℝ) ≤ K^D →
    1 ≤ R → 0 < (s:ℝ) → (s:ℝ) ≤ K → 0 < α → 0 < Q →
    100*α ≤ Q*precision (rate u D f) →
    R ≤ L → (s:ℝ)*R/α ≤ L → (s:ℝ)*R/Q ≤ L →
    Budget T (Fintype.card J) (Fintype.card (Fin s × I))
      (Fintype.card (Fin s → Option Y.J)) (Fintype.card N.J) F L (rate u D f) →
    logCard (Fin s → Option I) ≤ T →
    Bound C R → (∀ j, Bound (Y.B j) R) → (∀ j, Bound (N.B j) R) →
    (∀ i, Y.adm (β i)) →
    (∀ x, 0 < μ x → Candidate N Y C β F α Q (p x) (y x)) →
    ∃ b : Fin s → G → ℝ, (∀ l, Y.adm (b l)) ∧
      exp (-(K^f/2)) < μ.prob (fun x => Violates N C α (p x) b)

end LogRank.ScaleTransfer.Coord
