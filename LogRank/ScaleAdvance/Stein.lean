module

public import LogRank.ScaleAdvance.Local

/-!
# The discrepancy estimate implies the one-law Stein recurrence
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function

/-- A pencil with the marked input variable exposed gives the discrepancy
estimate for the separated-sample test. -/
def GapBound : Prop :=
  ∀ {X Z I J : Type} [Fintype X] [Fintype Z] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {μ : Law X} {b : ReplaceData}
    {T : Tape X Z b.p} {C : Chart X Z b.p} {D : Scenario T C} {G R τ δ κ ε : ℝ},
    D.Prepared μ G → b.Checks G R τ δ κ ε → D.Untested μ →
    Fintype.card I + Fintype.card J ≤ b.m →
    ∀ (f : I → Role T.Labels C.H) (g : J → Role T.Labels C.H),
      (∀ i, (f i).valid) → (∀ j, (g j).valid) →
    ∀ A : Matrix (J → Z) (I → Z) ℝ, Small A → ∀ i : I,
      ∃ K : X → Matrix (J → Z) C.H ℝ,
        (∀ x, 0 < μ x → Op (K x) b.inputCap) ∧
        (∀ x, 0 < μ x → ∀ y, K x *ᵥ y =
          A *ᵥ product (fun k => D.fields.eval (update f i (.fixed y) k) x)) ∧
        |jointGap μ K D.r (D.twin ∘ g)| ≤ (1+2*b.B₀)^b.m*(2*τ)

theorem stein_of_gap (hs : GapBound) : PreparedStein := by
  intro X Z _ _ μ b T C D G R τ δ κ ε p q ho I J _ _ _ _ hm f g hf hg A hA i hi
  obtain ⟨K,hk,he,hgap⟩ := hs p q ho hm f g hf hg A hA i
  have hrec := recurrence (g := g) he hi
  unfold interaction at hrec
  rw [hrec,abs_mul,abs_of_nonneg q.B0X.nn]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add hgap (local_sum p q ho (by omega) hg hk))) q.B0X.nn).trans (gap_budget q)

#print axioms stein_of_gap

end LogRank.ScaleAdvance
