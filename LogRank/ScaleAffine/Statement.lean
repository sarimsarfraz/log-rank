module

public import LogRank.ScaleAffine.Interface

/-!
# The affine moment comparison after adjoining a Gaussian covariance
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

/-- A Stein comparison and a terminal comparison without high variables suffice
to compare all words without base variables to the affine Gaussian model. -/
def Affine : Prop :=
  ∀ {D V W X Z : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype W]
    {guard : Guard D V Z} {μ ν : Law X} {H : Fields D V X Z} {P : Formal D V W Z}
    {r w : X → V → ℝ} {Γ : Mat V} {b B δ ε ω : ℝ} {m : ℕ},
    1 ≤ m → 1 ≤ B → 1 ≤ b → b ≤ B →
    0 ≤ δ → 0 ≤ ε → 0 ≤ ω → ω ≤ 1 →
    Bdd μ r 1 → Bdd μ w 2 →
    Bdd ν H.F B → Bdd ν H.G B → (∀ i, Bdd ν (H.d i) B) →
    (∀ x, 0 < ν x → Bound (H.L x) B) →
    ∀ hΓ : Γ.PosSemidef, Γ.trace ≤ 5 →
    (Γ - (second μ r + moment μ r w + moment μ w r)).PosSemidef →
    (Γ - (second μ r + moment μ r w + moment μ w r)).trace ≤ 2*ω →
    Stein μ ν H r w b m ε →
    comparison guard ν H P m .F δ →
    comparison guard ν H (gaussian P hΓ b) m .G (wordLoss m B * (δ+ε+ω))

end LogRank.ScaleAffine
