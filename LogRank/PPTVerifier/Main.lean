module
public import LogRank.PPTVerifier.Sound
public import LogRank.PPTVerifier.Resources
public import LogRank.PPTVerifier.Implementation
public import LogRank.PPTVerifier.Repeat

/-! Finite single-proof verification by selecting one uniformly random slot in each group. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Verifier
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {X : Type} {B : X → Type} {t : ℕ}

variable [Fintype X] [DecidableEq X]

/-- The same number of slots works for every verifier on the given registers.
The slot choice is specified by `pick`, and `resources` bounds its bit and qubit counts. -/
theorem simulation (h : Multi.Approximation 32) (B : X → Type)
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ t : ℕ, required B Δ ≤ (2:ℝ)^t ∧ (2:ℝ)^t ≤ 1 + 2 * required B Δ ∧
      ∀ M : Mat (Proofs B), Measurement M →
        (combined t M).PosSemidef ∧ (1 - combined t M).PosSemidef ∧
        (∀ G : State (Slots B t), readout (combined t M) G.A = accept M G) ∧
        (∀ β, accept M (repeatProof t β) = readout M (product β).A) ∧
        ∀ s : ℝ, (∀ β, readout M (product β).A ≤ s) →
          ∀ G : State (Slots B t), accept M G ≤ s + Δ/2 := by
  obtain ⟨hl,hu⟩ := depth_bounds B Δ
  refine ⟨depth B Δ,hl,hu,fun M hm => ?_⟩
  obtain ⟨hp,hn⟩ := binary (depth B Δ) hm
  exact ⟨hp,hn,implements M,completeness M _,fun _ hs => soundness h hΔ hl hm hs⟩

variable [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]

/-- For a threshold gap c−s, the accepting threshold remains c and the
soundness threshold grows to the midpoint of s and c. -/
theorem gap (h : Multi.Approximation 32) {M : Mat (Proofs B)} (hm : Measurement M)
    {s c : ℝ} (hgap : s < c) :
    let t := depth B (c-s)
    ((∃ β, c ≤ readout M (product β).A) →
      ∃ G : State (Slots B t), c ≤ readout (combined t M) G.A) ∧
    ((∀ β, readout M (product β).A ≤ s) →
      ∀ G : State (Slots B t), readout (combined t M) G.A ≤ (c+s)/2) := by
  constructor
  · rintro ⟨β,hβ⟩
    exact ⟨repeatProof _ β,by rw [implements,completeness]; exact hβ⟩
  · intro hs G
    rw [implements]
    refine (soundness h (sub_pos.mpr hgap) (depth_bounds B (c-s)).1 hm hs G).trans_eq ?_
    ring

end LogRank.PPT.Verifier
