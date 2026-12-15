module
public import LogRank.ScaleModel.Family

/-! Active and recorded maps at the end of a dimension pass. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {X Z W : Type} [Fintype X] [Fintype Z] [Fintype W] {p : ℕ}

structure Chart (X Z : Type) (p : ℕ) where
  U : Type
  H : Type
  fu : Fintype U
  fh : Fintype H
  A : Coeff p U H Z
  u : X → U → ℝ

attribute [instance] Chart.fu Chart.fh

namespace Chart
variable (C : Chart X Z p)

def map (x : X) : Matrix Z C.H ℝ := atPower C.A (C.u x)

structure Valid (μ : Law X) (d P S M : ℝ) : Prop where
  dim : (Fintype.card C.U:ℝ) ≤ d
  unit : Bdd μ C.u 1
  caps : ∀ x, 0 < μ x → Caps C.A (C.u x) P S
  bounded : ∀ x, 0 < μ x → Op (C.map x) M

end Chart

structure Tape (X Z : Type) (p : ℕ) where
  D : Type
  fd : Fintype D
  entry : D → Chart X Z p

attribute [instance] Tape.fd

namespace Tape
variable (T : Tape X Z p)

abbrev Old := Σ i, {y : (T.entry i).H → ℝ // vnorm y ≤ 1}
abbrev Labels := Option T.Old
abbrev Tag := Option T.Labels

/-- An evaluation of a recorded map. The label none is the retained low stack. -/
def recorded (r : X → Z → ℝ) : T.Labels → X → Z → ℝ
  | none => r
  | some ⟨i,y⟩ => fun x => (T.entry i).map x *ᵥ y.val

/-- A tag is either the active stack or one of the recorded labels. -/
def apply (f r : X → Z → ℝ) : T.Tag → X → Z → ℝ
  | none => f
  | some t => T.recorded r t

structure Form (W : Type) where
  active : Z → MvPolynomial W ℝ
  retained : Z → MvPolynomial W ℝ
  maps : ∀ i, ((T.entry i).H → ℝ) →ₗ[ℝ] (Z → MvPolynomial W ℝ)

namespace Form
variable {T}

def eval (P : T.Form W) : T.Tag → Z → MvPolynomial W ℝ
  | none => P.active
  | some none => P.retained
  | some (some ⟨i,y⟩) => P.maps i y.val

end Form

variable {F : Collection X} (R : Tape X F.Z p)

def permitted (k : ℕ) (i : F.L) (a : R.Tag) : Prop :=
  k < F.level i ∨ a = some none

def observed (f r : X → F.Z → ℝ) (i : F.L) (a : R.Tag)
    (x : X) (z : F.U i) : ℝ := R.apply f r a x ⟨i,z⟩

def predicted (P : R.Form W) (i : F.L) (a : R.Tag)
    (z : F.U i) : MvPolynomial W ℝ := P.eval a ⟨i,z⟩

structure Degree (P : R.Form W) (k : ℕ) : Prop where
  active : ∀ i : F.L, k < F.level i → ∀ z, (P.active ⟨i,z⟩).totalDegree ≤ F.weight i
  retained : ∀ i : F.L, F.level i ≤ k → ∀ z, (P.retained ⟨i,z⟩).totalDegree ≤ F.weight i
  maps : ∀ i : F.L, k < F.level i → ∀ j y z, (P.maps j y ⟨i,z⟩).totalDegree + 1 ≤ F.weight i

def Compare (μ : Law X) (f r : X → F.Z → ℝ)
    (P : R.Form W) (k m : ℕ) (δ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (a : I → F.L) (b : J → F.L), F.budget a + F.budget b ≤ m →
    ∀ (s : I → R.Tag) (t : J → R.Tag),
      (∀ i, R.permitted k (a i) (s i)) → (∀ j, R.permitted k (b j) (t j)) →
    ∀ A : Matrix (∀ j, F.U (b j)) (∀ i, F.U (a i)) ℝ, Small A →
      |actualTest μ A (fun i => R.observed f r (a i) (s i))
          (fun j => R.observed f r (b j) (t j)) -
        formalTest A (fun i => R.predicted P (a i) (s i))
          (fun j => R.predicted P (b j) (t j))| ≤ δ

end Tape

/-- Terminal pruning of the low variables and an application of the smaller model theorem. -/
def Terminal : Prop :=
  ∀ {b : Pass} {ζ ε : ℝ}, b.Tail ζ ε →
    Promise b.s.T b.mid b.m b.W' b.δ' b.c' →
    ∀ {X : Type} [Fintype X] {μ : Law X} (F : Collection X), F.Valid μ b.s.T b.n b.W →
      (Fintype.card F.Z:ℝ) ≤ b.z →
      ∀ (T : Tape X F.Z b.p) (f : X → F.Z → ℝ), Fintype.card T.D ≤ b.n →
        (∀ i, (Fintype.card (T.entry i).H:ℝ) ≤ b.z) →
        (∀ i, (T.entry i).Valid μ b.low b.depth.P b.depth.S b.s.bound) →
        Expressed μ b.p f b.low b.low b.depth.P b.depth.S →
        ∃ (ν : Law X) (W : Type) (_ : Fintype W) (P : T.Form W),
          Shift μ ν (b.cost b.mid) ∧ T.Degree P b.mid ∧
          T.Compare ν f (F.retained b.mid b.W) P b.mid b.m b.η

end LogRank.ScaleModel
