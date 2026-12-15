module
public import LogRank.ScaleCommon.Inputs
public import LogRank.ScaleFock.Spec

/-! Common polynomial moments for arbitrary real vector fields on one finite law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCommon
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers ScalePass

variable {α C E K U H δ : ℝ} {n d m i j k : ℕ}

variable {X L I J W : Type} [Fintype X] [Fintype L] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Fintype W] {V : L → Type} [∀ l, Fintype (V l)]
  {μ ν : Law X} {f : ∀ l, X → V l → ℝ} {P : ∀ l, V l → MvPolynomial W ℝ}

/-- The rectangular moment matrix on the changed law. -/
def observed (ν : Law X) (f : ∀ l, X → V l → ℝ) (a : I → L) (b : J → L) :
    Matrix (∀ i, V (a i)) (∀ j, V (b j)) ℝ :=
  moment ν (fun x u => ∏ i, f (a i) x (u i)) (fun x v => ∏ j, f (b j) x (v j))

/-- The common holomorphic polynomial model, using the exact monomial
factorial rule for pairing two words. -/
def predicted (P : ∀ l, V l → MvPolynomial W ℝ) (a : I → L) (b : J → L) :
    Matrix (∀ i, V (a i)) (∀ j, V (b j)) ℝ :=
  Matrix.of fun u v => ScaleFock.inner (∏ i, P (a i) (u i)) (∏ j, P (b j) (v j))

/-- Positions are arbitrary finite types. Labels may be repeated and
either type may be empty. The length bound applies separately to each word. -/
def Matches (ν : Law X) (f : ∀ l, X → V l → ℝ) (P : ∀ l, V l → MvPolynomial W ℝ)
    (d : ℕ) (δ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J],
    Fintype.card I ≤ d → Fintype.card J ≤ d → ∀ (a : I → L) (b : J → L),
      nuclear (observed ν f a b - predicted P a b) ≤ δ

/-- Neither the law nor the polynomials can depend on the pair of words. -/
def CommonModel (α C : ℝ) : Prop :=
  ∀ {n d : ℕ} {K H δ : ℝ}, 9 ≤ n → 2 ≤ K → 1 ≤ H → 0 < δ → δ < 1 →
    threshold C n d H δ ≤ log K →
    ∀ {X L : Type} [Fintype X] [Fintype L] {V : L → Type} [∀ l, Fintype (V l)],
    (Fintype.card L:ℝ) ≤ H → (∀ l, (Fintype.card (V l):ℝ) ≤ (K^α)^n) →
    ∀ (μ : Law X) (f : ∀ l, X → V l → ℝ), (∀ l, Bdd μ (f l) 1) →
      ∃ (ν : Law X) (W : Type) (_ : Fintype W) (P : ∀ l, V l → MvPolynomial W ℝ),
        Shift μ ν (K^(1/4:ℝ)) ∧ (∀ l z, (P l z).totalDegree ≤ n-3) ∧ Matches ν f P d δ

end LogRank.ScaleCommon
