module
public import LogRank.TangentOptimize.Bins
public import LogRank.TangentOptimize.Charges
public import LogRank.TangentOptimize.Final
public import LogRank.TangentOptimize.Gain

/-! Optimization data and the inductive invariant for a bounded number of trials. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def attempts (J : ℕ) (H : ℝ) := ⌈4*H^2⌉₊ + J

def budget (K α σ : ℝ) (n : ℕ) := (n:ℝ)*(3*K^(α+σ))

structure Control (J : ℕ) (L s H R K D β α σ : ℝ) : Prop extends Tariff J L s H R where
  base : 2 ≤ K
  dim : 1 ≤ D
  precision : 0 < β
  precision' : β ≤ 1/100
  dimension : (J:ℝ)*(2*K^(3*D)) ≤ K^(4*D)
  bin_price : log (binCost H R β) ≤ K^(α+σ)
  unit_price : 1 ≤ K^(α+σ)
  full_price : budget K α σ (attempts J H) ≤ K^(α+2*σ)
  regular : ∀ {X Z : Type} [Fintype X] [Fintype Z] {μ : Law X} (f : X → Z → ℝ),
    (Fintype.card Z : ℝ) ≤ K^(3*D) → Bdd μ f 1 →
    ∃ ν : Law X, Change μ ν (K^(α+σ)) ∧ Scalar ν K α f ∧ Mixed ν K α f (fun _ (_ : Unit) => 1)

structure Trial (X Y : Type) [Fintype X] [Fintype Y] {J : ℕ}
    (A B : Index J → Type) [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] where
  μ : Law X
  u : X → Y → ℝ
  F : ∀ j, Matrix Y (A j × B j) ℝ
  L : Index J → ℝ
  Lstar : ℝ
  s : ℝ
  H : ℝ
  R : ℝ
  K : ℝ
  D : ℝ
  β : ℝ
  α : ℝ
  σ : ℝ
  costs : Control J Lstar s H R K D β α σ
  dimY : (Fintype.card Y : ℝ) ≤ K^(3*D)
  dimA : ∀ j, (Fintype.card (A j) : ℝ) ≤ K^(3*D)
  dimB : ∀ j, (Fintype.card (B j) : ℝ) ≤ K^(3*D)
  bdd : Bdd μ u 1
  mono : Monotone L
  one : ∀ j, 1 ≤ L j
  cap : ∀ j, L j ≤ Lstar
  op : ∀ j, Op (F j) (L j)
  ext : ∀ ν : Law X, Change μ ν (K^(α+2*σ)) → ∀ j,
    External ν u (F j) (s^2/(100*(J:ℝ)^2*H^4))

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B)

def rad (q : Index J) := radius J (t.L q) t.H t.s

def level (n k : ℕ) :=
  t.s - debit J t.s - ((J:ℝ)-k)*(2*debit J t.s) + ((n:ℝ)+k-J)*credit t.H

def value (q : Index J) (b : ∀ j, A j → ℝ) (x : X) :=
  objective (t.u x) (nonlinear t.F (pos q)) (linear t.F (pos q) b)
    (fstMap A B q) (b q) t.H (t.rad q)

def wins : Prop :=
  ∃ (ν : Law X) (q : Index J) (y : X → A q → ℝ) (r : Route X Y (A q)),
    Change t.μ ν (t.K^(t.α+2*t.σ)) ∧ Bdd ν y 1 ∧ Scalar ν t.K t.α y ∧
    Mixed ν t.K t.α y (fun _ (_ : Unit) => 1) ∧
    1/400 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) ∧
    r.Valid ν t.u y t.K t.D t.H t.R ((J:ℝ)*t.L q) t.β

def actual (n : ℕ) := budget t.K t.α t.σ n

structure Active (n : ℕ) (ν : Law X) (q : Index J)
    (b : ∀ j, A j → ℝ) (f : X → Slots A B → ℝ) : Prop where
  length : J ≤ n + pos q
  spent : Change t.μ ν (t.actual n)
  centers : ∀ j, vnorm (b j) ≤ t.H
  lower : ∀ x, 0 < ν x → t.level n (pos q) ≤ t.value q b x (f x)

def ready (n : ℕ) : Prop :=
  ∃ ν q b f, t.Active n ν q b f

end Trial

end LogRank.TangentOptimize
