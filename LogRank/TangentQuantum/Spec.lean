module
public import LogRank.ScaleModel.Spectrum
public import LogRank.ScaleCuts.Pencils
public import LogRank.TangentStates.Comparison

/-! A label tangent, its action on arbitrary named fields and its dual product estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower
variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S]

def Named (μ : Law X) (p : X → P → ℝ) (h : X → Y → ℝ) (b : ℝ) : Prop :=
  ∃ A : Matrix Y P ℝ, Op A b ∧ ∀ x, 0 < μ x → h x = A *ᵥ p x

def action (W : Matrix (X × U) X ℝ) (h : X → Y → ℝ) (x : X) (ij : U × Y) : ℝ :=
  ∑ y, W (x,ij.1) y * h y ij.2

def rms (μ : Law X) (h : X → Y → ℝ) : ℝ := √(μ.E fun x => vnorm (h x)^2)

def tilt (A : Matrix (U × Y) E ℝ) : Matrix Y (U × E) ℝ :=
  Matrix.of fun y i => A (i.1,y) i.2

def Admissible (A : Matrix (U × Y) E ℝ) (T : ℝ) : Prop :=
  Op A 1 ∧ Op (√(Fintype.card U : ℝ) • tilt A) T

def liftField (A : Matrix Y V ℝ) (h : X → U × V → ℝ) (x : X) (i : U × Y) : ℝ :=
  ∑ v, A i.2 v * h x (i.1,v)

def leibniz (W : Matrix (X × U) X ℝ) (y : X → Y → ℝ) (z : X → Z → ℝ)
    (x : X) (i : U × Y × Z) : ℝ :=
  action W (fun t => prodVec (y t) (z t)) x i -
    action W y x (i.1,i.2.1) * z x i.2.2 - y x i.2.1 * action W z x (i.1,i.2.2)

def adjointField (B : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ)
    (x : X) (z : Z) : ℝ :=
  ∑ i, ∑ y, B y (i,z) * a x i * h x y

def dualGap (μ : Law X) (W : Matrix (X × U) X ℝ) (B : Matrix Y (V × Z) ℝ)
    (a : X → V → ℝ) (h : X → Y → ℝ) (z : X → U × Z → ℝ) : ℝ :=
  μ.E (fun x => z x ⬝ᵥ action W (adjointField B a h) x) -
    μ.E (fun x => (liftField B (fun t i => a t i.2.1 * z t (i.1,i.2.2)) x) ⬝ᵥ action W h x)

def rotation (A : Matrix (Y × S) (V × S) ℝ) (s : X → S → ℝ)
    (w : X → U × V → ℝ) (x : X) (i : U × Y) : ℝ :=
  ∑ j, s x j * ∑ v, ∑ k, A (i.2,j) (v,k) * w x (i.1,v) * s x k

def size (K D e m T δ : ℝ) : ℝ :=
  2+D+1/e+log (2*m*T/δ)+log (2+log K)

def growth (C D e : ℝ) : ℝ := 10000 * exp (C*(D+1)/e)
def raw (b m : ℝ) : ℝ := 1000 * b^2 * m^(0.775 : ℝ)
def error (C D e b m δ : ℝ) : ℝ := growth C D e * b^2 * m^(-0.225 : ℝ) + δ
def rankCost (K D e m δ : ℝ) (L : ℕ) : ℝ := exp (size K D e m 1 δ ^ L)

def Dilute (μ : Law X) (u : X → U → ℝ) (ε : ℝ) : Prop :=
  ∃ Δ : Mat U, Δ.PosSemidef ∧ Δ.trace ≤ ε ∧
    Dom (second μ u) ((2 / (Fintype.card U : ℝ)) • (1 : Mat U) + Δ)

def Data {μ : Law X} (u : Signal μ U) (p : Signal μ P) (K D e σ b : ℝ) (m : ℕ) : Prop :=
  K^e ≤ (Fintype.card U : ℝ) ∧ (Fintype.card U : ℝ) ≤ K^D ∧
  (Fintype.card P : ℝ) ≤ K^D ∧ Dilute μ u.v (K^(-σ)) ∧
  Named μ p.v u.v b ∧ Named μ p.v (fun _ (_ : Unit) => 1) b ∧
  Scalar μ K e u.v ∧ Scalar μ K e (p.copies m).v ∧
  Scalar μ K e ((p.copies m).prod (p.copies m)).v ∧
  ∃ q : ℕ, 1 ≤ q ∧ log (Fintype.card U : ℝ) - (u.copies q).H/q +
    2*m*log (Fintype.card P : ℝ)/q ≤ 1.34 * log m

def Compressed (μ : Law X) (f : X → Y → ℝ) (r δ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : Matrix Y I ℝ),
    (Fintype.card I : ℝ) ≤ r ∧ Aᵀ * A = 1 ∧
      rms μ (fun x => f x - A *ᵥ (Aᵀ *ᵥ f x)) ≤ δ

structure Estimates {μ : Law X} (u : Signal μ U) (p : Signal μ P)
    (W : Matrix (X × U) X ℝ) (K D e b m T δ C : ℝ) (L : ℕ) : Prop where
  support : ∀ x i y, μ y = 0 → W (x,i) y = 0
  self : 0.06 ≤ (μ.E fun x => ∑ i, action W u.v x (i,i)) / √(Fintype.card U : ℝ)
  bound : ∀ {Y : Type} [Fintype Y] (h : X → Y → ℝ),
    rms μ (action W h) ≤ raw b m * rms μ h
  constant : rms μ (action W (fun _ (_ : Unit) => 1)) ≤ δ
  relative : ∀ {Y : Type} [Fintype Y] (h : X → Y → ℝ),
    (Fintype.card Y : ℝ) ≤ K^D → Bdd μ h 1 → Named μ p.v h b →
    rms μ (action W h) ≤ growth C D e * rms μ h + δ
  compress : ∀ {Y : Type} [Fintype Y] (h : X → Y → ℝ),
    (Fintype.card Y : ℝ) ≤ K^D → Bdd μ h 1 → Named μ p.v h b →
    Compressed μ (action W h) (rankCost K D e m δ L * Fintype.card Y / Fintype.card U) δ
  product : ∀ {Y Z : Type} [Fintype Y] [Fintype Z] (y : X → Y → ℝ) (z : X → Z → ℝ),
    Bdd μ y 1 → Named μ p.v y b → Bdd μ z 1 → Named μ p.v z b →
    rms μ (leibniz W y z) ≤ error C D e b m δ
  commute : ∀ {V Y Z E : Type} [Fintype V] [Fintype Y] [Fintype Z] [Fintype E]
    (a : X → V → ℝ) (h : X → Y → ℝ) (A : Matrix (U × Z) E ℝ)
    (w : X → E → ℝ) (B : Matrix Y (V × Z) ℝ) (l : ℝ),
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card Y : ℝ) ≤ K^D →
    (Fintype.card Z : ℝ) ≤ K^D → (Fintype.card E : ℝ) ≤ K^(2*D) →
    Bdd μ a 1 → Named μ p.v a b → Bdd μ h 1 → Named μ p.v h b →
    Admissible A T → Op B l →
    |dualGap μ W B a h (fun x => A *ᵥ w x)| ≤
      error C D e b m δ * l * rms μ w

def Tangent (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X U P : Type} [Fintype X] [Fintype U] [Fintype P] {μ : Law X}
    (u : Signal μ U) (p : Signal μ P) {K D e σ b T δ : ℝ} {m : ℕ},
    2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1 → 0 < σ → σ ≤ 1 → 1 ≤ b → 1 ≤ T →
    0 < δ → δ ≤ 1 → 1000 ≤ log m → b^1000 ≤ (m : ℝ) →
    (size K D e m T δ + 1/σ)^L ≤ log K →
    Data u p K D e σ b m →
    ∃ W : Matrix (X × U) X ℝ, Estimates u p W K D e b m T δ C L

def Rotations (L : ℕ) : Prop :=
  ∀ {X U V Y E S : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y]
    [Fintype E] [Fintype S] {μ : Law X} (s : Signal μ S)
    (v : X → E → ℝ) (B : Matrix (U × V) E ℝ) (A : Matrix (Y × S) (V × S) ℝ)
    {K D e T δ : ℝ} {m : ℕ}, 2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1 → 1 ≤ T →
    0 < δ → δ ≤ 1 → 1 ≤ m → size K D e m T δ ^ L ≤ log K →
    0 < Fintype.card U → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card Y : ℝ) ≤ K^D → (Fintype.card S : ℝ) ≤ K^(D*m) →
    Admissible B T → Op A T → Bdd μ v 1 →
    Scalar μ K e (fun x => prodVec (prodVec (v x) (s.v x)) (s.v x)) →
    Mixed μ K e (fun x => prodVec (v x) (s.v x)) s.v →
    let r := rotation A s.v (fun x => B *ᵥ v x)
    ∃ V' : Mat (U × Y), Admissible V' (exp (size K D e m T δ ^ L)) ∧
      Bdd μ r T ∧ rms μ (fun x => r x - V' *ᵥ r x) ≤ δ

end LogRank.TangentQuantum
