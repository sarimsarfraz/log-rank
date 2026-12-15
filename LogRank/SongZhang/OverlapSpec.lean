module
public import LogRank.SongZhang.Coupling

/-! The projection-overlap descent, packaged for use with the square-root coupling. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]

/-- A family of local linear predictors and the transport identity.
The Gaussian parameter throughout is twice the exponent coefficient. -/
structure Transport (z : X → ι → ℝ) (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) : Prop where
  bound : ∀ x a, t ≤ a → Dom ((J x a)ᵀ * J x a) ((4:ℝ) • (1 : Mat ι))
  mono : ∀ x a b, t ≤ b → b ≤ a → Dom ((J x a)ᵀ * J x a) ((J x b)ᵀ * J x b)
  factor : ∀ a b, t ≤ b → b < a →
    ∃ (β : Type) (_ : Fintype β) (A : X → Matrix X β ℝ) (V : X → Matrix β X ℝ),
      (∀ i, Small (A i)) ∧ (∀ x, Small (V x)) ∧
      ∀ i x, gauss z (a*b/(a-b)) i x • J i a = A i * V x * J x b

/-- Untouched rows have a small interpolation norm in the final metric. -/
def Ready (J : X → ℝ → Matrix X ι ℝ) (t : ℝ) (D : Mat ι) (i : X) : Prop :=
  Dom ((J i (2*t))ᵀ * J i (2*t)) ((1/(16*(Fintype.card ι:ℝ))^2) • D)

def update (J : X → ℝ → Matrix X ι ℝ) (t u : ℝ) (D : Mat ι) (x : X) : Mat ι :=
  D + u • ((J x t)ᵀ * J x t)

/-- One step of potential descent. The information charge for the
update will be paid separately using the Gaussian entropy bound. -/
def Overlap : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    (z : X → ι → ℝ) (J : X → ℝ → Matrix X ι ℝ) (t : ℝ),
    0 < Fintype.card ι → 1 ≤ t → Transport z J t →
    let d := (Fintype.card ι:ℝ)
    let l := log (2*d)
    ∃ F : Law X → Mat ι → ℝ,
      (∀ p, F p 1 ≤ C*d*l^2) ∧
      ∀ (p : Law X) (D : Mat ι), D.PosDef → Dom 1 D →
        0 ≤ F p D ∧
        (1/2 ≤ p.prob (Ready J t D) ∨
          ∃ (u c : ℝ) (hc : 0 ≤ c), 0 ≤ u ∧ u ≤ C*d^8 ∧ c ≤ C*t*l ∧
            p.E (fun x => F ((gaussian p z hc).post x) (update J t u D x)) ≤
              F p D - (1 + F p D)/(C*l^2))

end LogRank.SongZhang.Gram
