module
public import LogRank.ScaleTransfer.Spec
public import LogRank.ScaleModel.Change
public import LogRank.TangentStates.Spec

/-!
# Arity and a small first factor

The first statement records the entire real product witness. The second
also selects a small factor, with a costed change of law. The marginal
bound in both statements is measured on the original law.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U : Type} [Fintype X] [Fintype U] {μ : Law X}

def contract {J : Type} [DecidableEq J] {W : J → Type} [∀ i, Fintype (W i)]
    (i : J) (u : W i → ℝ) (z : (∀ i, W i) → ℝ) (a : ∀ j : {j // j ≠ i}, W j.val) :=
  ∑ w, u w * z ((Equiv.piSplitAt i W).symm (w,a))

def ProductWitness (a : Signal μ U) (K D e : ℝ) (m B A : ℕ) : Prop :=
  ∃ (q : ℕ) (W : Fin q → Type) (_ : ∀ i, Fintype (W i))
      (F : Matrix (∀ i, W i) U ℝ),
    2 ≤ q ∧ (q:ℝ) ≤ (2+D/e)^B ∧
    (∀ i, Fintype.card (W i) ≤ Fintype.card U ^ ⌈(m:ℝ)^((2+D/e)^B)⌉₊) ∧
    Small F ∧
    (∀ i (z : W i → ℝ), μ.E (fun x => vnorm (contract i z (F *ᵥ a.v x))^2) ≤
      K^(-e/10^5) * vnorm z^2) ∧
    exp (-(K^(e/5))) ≤ μ.prob (fun x => ∃ b : ∀ i, W i → ℝ,
      (∀ i, vnorm (b i) ≤ 1) ∧ 1/(m:ℝ)^(q^A) ≤ |(F *ᵥ a.v x) ⬝ᵥ product b|)

def Inverse (B H A : ℕ) : Prop :=
  ∀ {X U : Type} [Fintype X] [Fintype U] [DecidableEq U] {μ : Law X}
    (a : Signal μ U) {K D e : ℝ} {m : ℕ},
    2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1/10 →
    (2+D/e+log (2+log K))^H ≤ log (m:ℝ) → (2+D/e+log (m:ℝ))^H ≤ log K →
    K^(e/2000) ≤ (Fintype.card U:ℝ) → (Fintype.card U:ℝ) ≤ K^D →
    a.ensemble.Isotropic 2 →
    (∀ j : ℕ, 1 ≤ j → j ≤ 2*⌈(m:ℝ)^((2+D/e)^B)⌉₊ → Scalar μ K e (a.copies j).v) →
    1.30*log (m:ℝ) < a.H - (a.copies m).H/m →
    ProductWitness a K D e m B A

def SmallInverse (B H A : ℕ) : Prop :=
  ∀ {X U : Type} [Fintype X] [Fintype U] [DecidableEq U] {μ : Law X}
    (a : Signal μ U) {K D e : ℝ} {m : ℕ},
    2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1/10 →
    (2+D/e+log (2+log K))^H ≤ log (m:ℝ) → (2+D/e+log (m:ℝ))^H ≤ log K →
    K^(e/2000) ≤ (Fintype.card U:ℝ) → (Fintype.card U:ℝ) ≤ K^D →
    a.ensemble.Isotropic 2 →
    (∀ j : ℕ, 1 ≤ j → j ≤ 2*⌈(m:ℝ)^((2+D/e)^B)⌉₊ → Scalar μ K e (a.copies j).v) →
    1.30*log (m:ℝ) < a.H - (a.copies m).H/m →
    ∃ ρ : Law X, Change μ ρ (K^(3*e)) ∧
      ∃ j : ℕ, 2 ≤ j ∧ (j:ℝ) ≤ (2+D/e)^B ∧
      ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (M : Matrix U (V × W) ℝ),
        Small M ∧
        (Fintype.card V:ℝ) ≤ (Fintype.card U:ℝ)^(1/(j:ℝ))*(m:ℝ)^(j^A) ∧
        (Fintype.card W:ℝ) ≤ (Fintype.card U:ℝ) *
          ((Fintype.card U:ℝ)^(1/(j:ℝ))*(m:ℝ)^(j^A)) ∧
        (∀ z : V → ℝ, μ.E (fun x =>
          vnorm (fun w => ∑ v, z v * (Mᵀ *ᵥ a.v x) (v,w))^2) ≤
          K^(-e/10^5) * vnorm z^2) ∧
        ∃ (f : X → V → ℝ) (g : X → W → ℝ), Bdd ρ f 1 ∧ Bdd ρ g 1 ∧
          ∀ x, 0 < ρ x → 1/(m:ℝ)^(j^A) ≤ a.v x ⬝ᵥ (M *ᵥ prodVec (f x) (g x))

end LogRank.TangentArity

