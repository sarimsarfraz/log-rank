module
public import LogRank.TangentArity.Deficit
public import LogRank.TangentArity.TensorStrip

/-! Reshuffling the distinguished and anchor copies and identifying the divergence. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix

def blocksEquiv (ι : Type) (m n : ℕ) :
    (Fin (m*n) → ι) ≃ (Fin n → Fin m → ι) :=
  let e := Fintype.equivFinOfCardEq (by simp [Nat.mul_comm] :
    Fintype.card (Fin n × Fin m) = m*n)
  (e.symm.arrowCongr (Equiv.refl ι)).trans (Equiv.curry _ _ _)

lemma blocks_product {ι : Type} (m n : ℕ) (u : ι → ℝ) (v : Fin (m*n) → ι) :
    (∏ i, u (v i)) = ∏ j, ∏ k, u (blocksEquiv ι m n v j k) := by
  let e := Fintype.equivFinOfCardEq (by simp [Nat.mul_comm] :
    Fintype.card (Fin n × Fin m) = m*n)
  have h := Equiv.prod_comp e (fun t => u (v t))
  rw [Fintype.prod_prod_type] at h
  exact h.symm

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {μ : Law X} (a : Signal μ ι) (b : Signal μ κ)

lemma copies_mul_H (m n : ℕ) :
    (a.copies (m*n)).H = ((a.copies m).copies n).H :=
  Signal.H_pull _ _ (blocksEquiv ι m n) fun x v => blocks_product m n (a.v x) v

def combineEquiv (ι : Type) (m n : ℕ) :
    ((Fin n → ι) × (Fin n → Fin m → ι)) ≃ (Fin n → Fin (m+1) → ι) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => Fin m → ι)).symm.trans
    ((Equiv.refl (Fin n)).arrowCongr (peel m ι))

lemma copies_prod_H (m n : ℕ) :
    ((a.copies n).prod ((a.copies m).copies n)).H = (a.copies ((m+1)*n)).H := by
  rw [copies_mul_H]
  apply Signal.H_pull _ _ (combineEquiv ι m n)
  intro x v
  change (∏ j, a.v x (v.1 j)) * (∏ j, (a.copies m).v x (v.2 j)) = _
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => (tensorVec_cons (fun _ => a.v x) _ _).symm

theorem divergence (m n : ℕ) :
    ((a.prod (a.copies m)).copies n).ensemble.state.rel
      ((a.independent (a.copies m)).copies n).ensemble.state =
      E a ((m+1)*n) - E a (m*n) - E a n := by
  change ((a.prod (a.copies m)).ensemble.copies (Fin n)).state.rel
    ((a.independent (a.copies m)).ensemble.copies (Fin n)).state = _
  rw [Signal.copies_pair,Signal.copies_independent,State.pull_rel,Signal.rel_eq,Signal.II,
    copies_prod_H,← copies_mul_H,E,E,E]
  push_cast
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem support_copies (n : ℕ) :
    ((a.prod b).copies n).ensemble.state.AC ((a.independent b).copies n).ensemble.state := by
  change ((a.prod b).ensemble.copies (Fin n)).state.AC
    ((a.independent b).ensemble.copies (Fin n)).state
  rw [Signal.copies_pair,Signal.copies_independent]
  exact State.pull_ac _ _ _ ((a.copies n).ac (b.copies n))

end LogRank.TangentArity

