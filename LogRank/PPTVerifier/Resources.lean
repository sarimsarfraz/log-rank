module
public import LogRank.PPTVerifier.Size

/-! When proof dimensions are powers of two, count qubits and unbiased bits explicitly. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]

/-- The proof space grows by a factor equal to the number of slots in its qubit length.
There are t fair bits per register. Both lengths have polynomial upper bounds. -/
theorem resources {q : X → ℕ} (hq : ∀ j, Fintype.card (B j) = 2 ^ q j)
    {Δ : ℝ} (hΔ : 0 < Δ) (p : ℕ) (hp : 1 ≤ p * Δ) :
    let t := depth B Δ
    let n := Fintype.card X
    let L := ∑ j, q j
    Fintype.card (Proofs B) = 2^L ∧ Fintype.card (Slots B t) = 2^(2^t * L) ∧
      Fintype.card (Coins X t) = 2^(t * n) ∧ 2 ^ t ≤ overhead n L p ∧
      2^t * L ≤ overhead n L p * L ∧ t * n ≤ overhead n L p * n := by
  have hk := depth_cost hq hΔ p hp
  let t := depth B Δ
  have hh := (Nat.lt_pow_self (n := t) (by decide : 1 < 2)).le.trans hk
  exact ⟨proof_count hq,slot_count hq t,coin_count X t,hk,
    Nat.mul_le_mul_right _ hk,Nat.mul_le_mul_right _ hh⟩

end LogRank.PPT.Verifier
