module

public import LogRank.ScaleCuts.Spec

/-!
# Regularization and concentration of complex product complements
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {J H : Type} [Fintype J] {W : J → Type}

/-- The tensor of all slots except the distinguished one. -/
abbrev Rest (W : J → Type) (j : J) := (i : {i : J // i ≠ j}) → W i.val

/-- The complement of one high slot, including the entire low product. -/
def complement (j : J) (w : ∀ j, W j → ℂ) (s : H → ℂ) : Rest W j × H → ℂ :=
  productPair (product (fun i : {i : J // i ≠ j} => w i.val)) s

/-- A single bounded change of law yields stability of all the means and
controls the cost of replacing any complement by the product of means
in every real linear test of norm at most one. -/
def RegularProducts (L : ℕ) : Prop :=
  ∀ {X J : Type} [Fintype X] [Fintype J] {W : J → Type} [∀ j, Fintype (W j)]
    {H : Type} [Fintype H] {K D : ℝ}, 2 ≤ K → 1 ≤ D →
    (2 + D + Fintype.card J)^L ≤ log K →
    Nonempty ((∀ j, W j) × H) →
    (Fintype.card ((∀ j, W j) × H) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ),
    (∀ x, 0 < μ x → (∀ j, cnorm (w x j) ≤ 1) ∧ cnorm (s x) ≤ 1) →
    ∃ ν : Law X, Change μ ν (K^(base/8)) ∧ (∀ j, Stable ν K (fun x => w x j)) ∧
      Stable ν K s ∧
      ∀ (j : J) (t : Rest W j × H → ℝ), vnorm t ≤ 1 →
        ν.E (fun x => ‖(complement j (w x) (s x) -
          complement j (fun i => cmean ν (fun y => w y i)) (cmean ν s)) ⬝ᵥ
          (fun l => (t l : ℂ))‖) ≤ K^(-(base/1024))

end LogRank.ScaleProduct
