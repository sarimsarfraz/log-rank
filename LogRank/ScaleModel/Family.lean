module
public import LogRank.ScaleAffine.Spec
public import LogRank.ScaleModel.PassSpec

/-! A mixed polynomial model preserving the weighted word budget. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer ScaleFock
variable {W I J X : Type}
  [Fintype W] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype X]
  {U : I → Type} {V : J → Type} [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]

def actualTest (μ : Law X) (A : Matrix (∀ j, V j) (∀ i, U i) ℝ)
    (f : ∀ i, X → U i → ℝ) (g : ∀ j, X → V j → ℝ) : ℝ :=
  μ.E fun x => product (fun j => g j x) ⬝ᵥ A *ᵥ product (fun i => f i x)

def formalTest (A : Matrix (∀ j, V j) (∀ i, U i) ℝ)
    (f : ∀ i, U i → MvPolynomial W ℝ) (g : ∀ j, V j → MvPolynomial W ℝ) : ℝ :=
  ∑ a, ∑ b, A b a * ScaleFock.inner (∏ i, f i (a i)) (∏ j, g j (b j))

structure Collection (X : Type) where
  L : Type
  fl : Fintype L
  U : L → Type
  fu : ∀ i, Fintype (U i)
  level : L → ℕ
  u : ∀ i, X → U i → ℝ

attribute [instance] Collection.fl Collection.fu

namespace Collection
variable (F : Collection X)

abbrev Z := Σ i, F.U i

def weight (i : F.L) := F.level i - 3
def budget (a : I → F.L) := ∑ i, F.weight (a i)

structure Valid (μ : Law X) (T : ℝ) (n : ℕ) (D : ℝ) : Prop where
  count : (Fintype.card F.L:ℝ) ≤ D
  lower : ∀ i, 9 ≤ F.level i
  upper : ∀ i, F.level i ≤ n
  dim : ∀ i, (Fintype.card (F.U i):ℝ) ≤ D*T^F.level i
  unit : ∀ i, Bdd μ (F.u i) 1

abbrev Form (W : Type) := ∀ i, F.U i → MvPolynomial W ℝ

def Compare (μ : Law X) (P : F.Form W) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (a : I → F.L) (b : J → F.L), F.budget a + F.budget b ≤ m →
    ∀ A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ, Small A →
      |actualTest μ A (fun i => F.u (a i)) (fun j => F.u (b j)) -
        formalTest A (fun i => P (a i)) (fun j => P (b j))| ≤ δ

def high (k : ℕ) (B : ℝ) (x : X) : F.Z → ℝ :=
  joinVec (fun _ => B⁻¹) (fun i => if k < F.level i then F.u i x else 0)

def retained (k : ℕ) (B : ℝ) (x : X) : F.Z → ℝ :=
  joinVec (fun _ => B⁻¹) (fun i => if F.level i ≤ k then F.u i x else 0)

end Collection

def Promise (T : ℝ) (n m : ℕ) (D δ c : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] (μ : Law X) (F : Collection X), F.Valid μ T n D →
    ∃ (ν : Law X) (W : Type) (_ : Fintype W) (P : F.Form W),
      Shift μ ν c ∧ (∀ i z, (P i z).totalDegree ≤ F.weight i) ∧ F.Compare ν P m δ

end LogRank.ScaleModel
