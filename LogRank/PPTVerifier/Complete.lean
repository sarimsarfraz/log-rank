module
public import LogRank.PPTMulti.Operational
public import LogRank.PPTVerifier.Main

/-! Finite single-proof simulation with explicit register and bit budgets. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable [Fintype X] [DecidableEq X]

/-- One product mixture for all the original acceptance effects. -/
theorem mixture [∀ j, Fintype (B j)] {Δ : ℝ} (hΔ : 0 < Δ)
    (ht : required B Δ ≤ (2:ℝ)^t) (G : State (Slots B t)) :
    ∃ W : State (Proofs B), W.A ∈ convexHull ℝ (powers Unit B (Single X)) ∧
      ∀ [∀ j, DecidableEq (B j)] (M : Mat (Proofs B)), Measurement M →
        |accept M G - readout M W.A| ≤ Δ/2 :=
  common Multi.approximation hΔ ht G

/-- The simulation width is independent of the accepting measurement. -/
theorem single_proof (B : X → Type)
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ t : ℕ, required B Δ ≤ (2:ℝ)^t ∧ (2:ℝ)^t ≤ 1 + 2 * required B Δ ∧
      ∀ M : Mat (Proofs B), Measurement M →
        (combined t M).PosSemidef ∧ (1 - combined t M).PosSemidef ∧
        (∀ G : State (Slots B t), readout (combined t M) G.A = accept M G) ∧
        (∀ β, accept M (repeatProof t β) = readout M (product β).A) ∧
        ∀ s : ℝ, (∀ β, readout M (product β).A ≤ s) →
          ∀ G : State (Slots B t), accept M G ≤ s + Δ/2 :=
  simulation Multi.approximation B hΔ

variable [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]

theorem midpoint {M : Mat (Proofs B)} (hm : Measurement M) {s c : ℝ} (hgap : s < c) :
    let t := depth B (c-s)
    ((∃ β, c ≤ readout M (product β).A) →
      ∃ G : State (Slots B t), c ≤ readout (combined t M) G.A) ∧
    ((∀ β, readout M (product β).A ≤ s) →
      ∀ G : State (Slots B t), readout (combined t M) G.A ≤ (c+s)/2) :=
  gap Multi.approximation hm hgap

/-- Polynomial overhead in the total input proof length, proof count and
an integer upper bound on the inverse gap. -/
theorem qubits {q : X → ℕ} (hq : ∀ j, Fintype.card (B j) = 2 ^ q j)
    {s c : ℝ} (hgap : s < c) (p : ℕ) (hp : 1 ≤ p * (c-s)) :
    let t := depth B (c-s)
    let n := Fintype.card X
    let L := ∑ j, q j
    let K := 1 + 2048 * n * (n + L) * p^2
    Fintype.card (Proofs B) = 2^L ∧ Fintype.card (Slots B t) = 2^(2^t * L) ∧
    Fintype.card (Coins X t) = 2^(t * n) ∧ 2 ^ t ≤ K ∧ 2^t * L ≤ K * L ∧ t * n ≤ K * n ∧
    ∀ M : Mat (Proofs B), Measurement M →
      (combined t M).PosSemidef ∧ (1 - combined t M).PosSemidef ∧
      (∀ G : State (Slots B t), readout (combined t M) G.A = accept M G) ∧
      ((∃ β, c ≤ readout M (product β).A) →
        ∃ G : State (Slots B t), c ≤ readout (combined t M) G.A) ∧
      ((∀ β, readout M (product β).A ≤ s) →
        ∀ G : State (Slots B t), readout (combined t M) G.A ≤ (c+s)/2) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := resources hq (sub_pos.mpr hgap) p hp
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,fun M hm => ?_⟩
  obtain ⟨hM,hN⟩ := binary (depth B (c-s)) hm
  exact ⟨hM,hN,implements M,midpoint hm hgap⟩

end LogRank.PPT.Verifier
