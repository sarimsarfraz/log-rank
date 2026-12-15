module
public import LogRank.PowersEntropy.Diminishing
public import LogRank.PowersEntropy.Tests.Classical
public import LogRank.PowersEntropy.Tests.Compress
public import LogRank.PowersEntropy.Support
public import LogRank.SongZhang.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Pure-state preparations sharing a law, and rel_eq information across two labels. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  {μ : Law X}


structure Signal {X : Type} [Fintype X] (μ : Law X) (ι : Type) [Fintype ι] where
  v : X → ι → ℝ
  unit : ∀ x, 0 < μ x → v x ⬝ᵥ v x = 1

namespace Signal
variable (a : Signal μ ι) (b : Signal μ κ)

def ensemble : Ensemble X ι := ⟨μ,a.v,a.unit⟩
def H [DecidableEq ι] : ℝ := a.ensemble.state.H

def prod : Signal μ (ι × κ) where
  v x := pairVec (a.v x) (b.v x)
  unit x hx := by rw [pair_dot,a.unit x hx,b.unit x hx,one_mul]

def copies (N : ℕ) : Signal μ (Fin N → ι) :=
  ⟨(a.ensemble.copies (Fin N)).s,(a.ensemble.copies (Fin N)).unit⟩

def independent : Signal (μ.samples Bool) (ι × κ) where
  v f := pairVec (a.v (f true)) (b.v (f false))
  unit f hf := by
    rw [pair_dot,a.unit _ (Law.tensor_pos (fun _ => μ) hf true),
      b.unit _ (Law.tensor_pos (fun _ => μ) hf false),one_mul]

def II [DecidableEq ι] [DecidableEq κ] : ℝ := a.H + b.H - (a.prod b).H

/-- Two differently sized coordinates of the dependent preparation API. -/
def slot (ι κ : Type) : Bool → Type
  | true => ι
  | false => κ

instance (ι κ : Type) [Fintype ι] [Fintype κ] (i : Bool) :
    Fintype (slot ι κ i) := match i with
  | true => inferInstanceAs (Fintype ι)
  | false => inferInstanceAs (Fintype κ)

instance (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (i : Bool) :
    DecidableEq (slot ι κ i) := match i with
  | true => inferInstanceAs (DecidableEq ι)
  | false => inferInstanceAs (DecidableEq κ)

def pairEquiv (ι κ : Type) : ι × κ ≃ (∀ i, slot ι κ i) where
  toFun z
    | true => z.1
    | false => z.2
  invFun f := (f true,f false)
  left_inv _ := rfl
  right_inv f := funext fun i => by cases i <;> rfl

def bundle : Bundle μ (slot ι κ) where
  v
    | true => a.v
    | false => b.v
  unit i := by cases i; exact b.unit; exact a.unit

lemma paired :
    (a.prod b).ensemble.state = (a.bundle b).common.state.pull (pairEquiv ι κ) := by
  apply Ensemble.state_pull
  · rfl
  intro x i
  change _ = ∏ j, (a.bundle b).v j x (pairEquiv ι κ i j)
  rw [Fintype.prod_bool]
  rfl

lemma crossed :
    (a.independent b).ensemble.state = (a.bundle b).independent.state.pull (pairEquiv ι κ) := by
  apply Ensemble.state_pull
  · rfl
  intro x i
  change _ = ∏ j, (a.bundle b).v j (x j) (pairEquiv ι κ i j)
  rw [Fintype.prod_bool]
  rfl

lemma ac : (a.prod b).ensemble.state.AC (a.independent b).ensemble.state := by
  rw [a.paired,a.crossed]
  exact State.pull_ac _ _ _ (a.bundle b).ac

variable [DecidableEq ι] [DecidableEq κ]

lemma rel_eq :
    (a.prod b).ensemble.state.rel (a.independent b).ensemble.state = a.II b := by
  rw [a.paired,a.crossed,State.pull_rel,Bundle.rel,Fintype.sum_bool,II,H,H,H,a.paired,
    State.pull_H]
  rfl

lemma nonneg : 0 ≤ a.II b := by rw [← rel_eq]; exact State.rel_nonneg _ _ (a.ac b)

lemma H_nonneg : 0 ≤ a.H := a.ensemble.state.H_nonneg

lemma H_le : a.H ≤ log (Fintype.card ι:ℝ) := by
  have ht := a.ensemble.state.rank_pos
  exact a.ensemble.state.H_le_log_rank.trans (log_le_log (by positivity)
    (Nat.cast_le.mpr (rank_le_card_width _)))

lemma H_pull (e : ι ≃ κ) (h : ∀ x i, a.v x i = b.v x (e i)) : a.H = b.H := by
  rw [H,H,Ensemble.state_pull a.ensemble b.ensemble e rfl h,State.pull_H]

lemma comm : a.II b = b.II a := by
  have ht : (a.prod b).H = (b.prod a).H :=
    H_pull _ _ (Equiv.prodComm ι κ) fun x i => mul_comm _ _
  rw [II,II,ht,add_comm a.H b.H]

end Signal
end LogRank.CubePower
