module
public import LogRank.TangentQuantum.Spec
public import LogRank.ScaleModel.Normalize
public import LogRank.ScaleTransfer.Concentration

/-! Interfaces for pointwise optimization and transport chosen before the final law. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


abbrev Index (J : ℕ) := {j : Fin (J+1) // 2 ≤ j.val}

def penalty (J : ℕ) (L s : ℝ) :=
  10^6 * (J+1:ℝ) * log (10^6*(J+1:ℝ)*L/s) / s

def rangeCost (J : ℕ) (L s : ℝ) :=
  10^6*(J+1:ℝ)*L*penalty J L s/s

def stepCost (D R : ℝ) := (2+D+R)^100

def score (u t : Y → ℝ) := u ⬝ᵥ t - (t ⬝ᵥ t)/2

def fit {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (F : ∀ j, Matrix Y (A j × B j) ℝ)
    (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) :=
  ∑ j, F j *ᵥ prodVec (a j x) (c j x)

def External (μ : Law X) (u : X → Y → ℝ) (F : Matrix Y (P × Z) ℝ) (ε : ℝ) : Prop :=
  ∀ v : P → ℝ, μ.E (fun x => vnorm ((ScaleModel.slice F v)ᵀ *ᵥ u x)^2) ≤ ε * vnorm v^2

def move (A : X → Matrix Y Z ℝ) (z : X → U × Z → ℝ) (x : X) :=
  liftField (A x) z x

def seed (X U : Type) [Fintype U] (_ : X) (i : U × U) : ℝ :=
  if i.1 = i.2 then (√(Fintype.card U : ℝ))⁻¹ else 0

def Certificate (μ : Law X) (z : X → U × Y → ℝ) (K M : ℝ) : Prop :=
  2 ≤ K ∧ 2 ≤ M ∧ Bdd μ z M ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (S : Type) (_ : Fintype S) (s : Signal μ S) (A : Matrix (Y × S) (U × S) ℝ),
        (Fintype.card S : ℝ) ≤ K^(M/δ) ∧ Op A M ∧
        Bdd μ (fun x => z x - rotation A s.v (seed X U) x) δ

def Almost (μ : Law X) (z : X → U × Y → ℝ) (T δ : ℝ) : Prop :=
  ∃ A : Mat (U × Y), Admissible A T ∧ Bdd μ (fun x => z x - A *ᵥ z x) δ

structure Route (X Y Z : Type) where
  I : Type
  [fin : Fintype I]
  variableField : X → I → ℝ
  residual : X → Y → ℝ
  aux : X → Matrix I Z ℝ
  old : X → Matrix Y Z ℝ

attribute [instance] Route.fin

def loss (H R A H' β b m G ε ζ : ℝ) :=
  1000*(H+1)^6*(H'+1)^2*A*G*b^2*m^(-0.225:ℝ) +
    R^10*(H'+1)^2*(1+raw b m)*(β+ε+ζ)

structure Route.Valid (r : Route X Y Z) (μ : Law X) (u : X → Y → ℝ)
    (y : X → Z → ℝ) (K D H R A β : ℝ) : Prop where
  dim : (Fintype.card r.I : ℝ) ≤ K^(4*D)
  var : Bdd μ r.variableField 1
  res : Bdd μ r.residual 1
  auxBound : ∀ x, 0 < μ x → Op (r.aux x) (H^2)
  oldBound : ∀ x, 0 < μ x → Op (r.old x) (H^2)
  certAux : ∀ {U : Type} [Fintype U] {ν : Law X} {z : X → U × Z → ℝ} {M : ℝ},
    ν.AC μ → Certificate ν z K M → Certificate ν (move r.aux z) K (stepCost D R * M)
  certOld : ∀ {U : Type} [Fintype U] {ν : Law X} {z : X → U × Z → ℝ} {M : ℝ},
    ν.AC μ → Certificate ν z K M → Certificate ν (move r.old z) K (stepCost D R * M)
  transport : ∀ {U P : Type} [Fintype U] [Fintype P] {ν : Law X}
      {v : Signal ν U} {p : Signal ν P} {W : Matrix (X × U) X ℝ}
      {e b m T ε C H' ζ : ℝ} {L : ℕ} {z : X → U × Z → ℝ},
    ν.AC μ → (Fintype.card U : ℝ) ≤ K^(5*D) → 1 ≤ b → 0 ≤ ε → 0 ≤ ζ → 1 ≤ H' →
    Estimates v p W K (5*D) e b m T ε C L →
    Named ν p.v r.variableField b → Named ν p.v r.residual b →
    Bdd ν z H' → Almost ν (move r.aux z) T ζ →
    |ν.E (fun x => z x ⬝ᵥ action W y x) -
       ν.E (fun x => move r.old z x ⬝ᵥ action W u x)| ≤
      loss H R A H' β b m (growth C (5*D) e) ε ζ

def optSize (K D J L s β σ : ℝ) :=
  2 + D + J + log (2+log K) + log L + log (1/s) + log (1/β) + 1/σ

def Optimize (n : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X}
    {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (u : X → Y → ℝ) (F : ∀ j, Matrix Y (A j × B j) ℝ)
    (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ)
    (L : Index J → ℝ) {K D Lstar s β α σ : ℝ},
    2 ≤ K → 1 ≤ D → 2 ≤ J → 1 ≤ Lstar → 0 < s → s ≤ 1/4 → 0 < β → β ≤ 1/100 →
    0.05 ≤ α → α ≤ 0.2 → 0 < σ → σ ≤ 1/100 →
    optSize K D J Lstar s β σ ^ n ≤ log K →
    (Fintype.card Y : ℝ) ≤ K^(3*D) → Bdd μ u 1 →
    (∀ j, (Fintype.card (A j) : ℝ) ≤ K^(3*D)) →
    (∀ j, (Fintype.card (B j) : ℝ) ≤ K^(3*D)) →
    Monotone L → (∀ j, 1 ≤ L j) → (∀ j, L j ≤ Lstar) → (∀ j, Op (F j) (L j)) →
    (∀ j, Bdd μ (a j) 1) → (∀ j, Bdd μ (c j) 1) →
    (∀ x, 0 < μ x → s ≤ score (u x) (fit F a c x)) →
    (∀ ν : Law X, Change μ ν (K^(α+2*σ)) → ∀ j,
      External ν u (F j) (s^2/(100*(J:ℝ)^2*(penalty J Lstar s)^4))) →
    ∃ (ν : Law X) (q : Index J) (y : X → A q → ℝ) (r : Route X Y (A q)),
      Change μ ν (K^(α+2*σ)) ∧ Bdd ν y 1 ∧ Scalar ν K α y ∧
      Mixed ν K α y (fun _ (_ : Unit) => 1) ∧
      1/400 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) ∧
      r.Valid ν u y K D (penalty J Lstar s) (rangeCost J Lstar s) ((J:ℝ)*L q) β

def prepSize (K D M δ : ℝ) :=
  2 + D + log (2+log K) + log (2*M/δ)

def testBound (K D M δ : ℝ) (n : ℕ) :=
  exp (prepSize K D M δ ^ n)

def Prepare (n : ℕ) : Prop :=
  ∀ {X U I : Type} [Fintype X] [Fintype U] [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
    {μ : Law X} (z : ∀ i, X → U × Y i → ℝ) {K D M δ α σ : ℝ},
    2 ≤ K → 1 ≤ D → 2 ≤ M → 0 < δ → δ ≤ 1 →
    0.05 ≤ α → α ≤ 0.2 → 0 < σ → σ ≤ 1/100 →
    (prepSize K D M δ + 1/σ)^n ≤ log K →
    0 < Fintype.card U → (Fintype.card U : ℝ) ≤ K^(5*D) →
    (Fintype.card I : ℝ) ≤ M →
    (∀ i, (Fintype.card (Y i) : ℝ) ≤ K^(5*D)) →
    (∀ i, Certificate μ (z i) K M) →
    ∃ ν : Law X, Change μ ν (K^(α+σ)) ∧
      ∀ i, Almost ν (z i) (testBound K D M δ n) δ

end LogRank.TangentOptimize
