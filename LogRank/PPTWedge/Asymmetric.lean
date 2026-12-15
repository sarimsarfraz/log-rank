module
public import LogRank.PPTWedge.AsymOverlap
public import LogRank.PPTWedge.AsymPerfect

/-! Exact acceptance and soundness of the single-sided construction. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Asym

variable {A B H S : Type}

lemma contained_pair [Fintype H] [DecidableEq H] (a : Three H) :
    ∃ b : Two H, score (test H) (atom a) (atom b) = 2 / 3 := by
  have hin : Function.Injective ((order a 1) ∘ (Fin.castSucc : Fin 2 → Fin 3)) :=
    (order_injective _ _).comp (Fin.castSucc_injective 2)
  obtain ⟨b, σ, hσ⟩ := order_exists hin
  refine ⟨b, le_antisymm (sound _ _) ?_⟩
  have hb := atom_bound (embed (three H)) (embed (two H)) (isometry _) (isometry _)
    a b (order a 1 2,()) ()
  rw [overlap_third _ _ σ hσ] at hb
  exact (by norm_num : (2 / 3 : ℝ) ≤ (1 + 1 / 3) / 2).trans hb

lemma optimal (S : Type) [Fintype S] [DecidableEq S] :
    hSep (test (Letters S)) = 2 / 3 ∧
    ∃ (a : Three (Letters S)) (b : Two (Letters S)),
      score (test (Letters S)) (atom a) (atom b) = 2 / 3 := by
  obtain ⟨a, _, _⟩ := order_exists (show Function.Injective (Sum.inl : Fin 3 → Letters S)
    from Sum.inl_injective)
  obtain ⟨b,hb⟩ := contained_pair a
  exact ⟨max_value sound _ _ hb, a, b, hb⟩

lemma cardinal (k : ℕ) : Fintype.card (Letters (Fin k)) = 2 * k + 3 := by
  rw [Fintype.card_sum, Fintype.card_prod]
  simp only [Fintype.card_fin]
  omega

end Asym

/-- A distinguished exterior triple versus k interchangeable exterior pairs.
The score can equal two thirds already on basis states. -/
theorem one_sided (k : ℕ) : OneSided k := by
  open Asym in
    obtain ⟨w, hs, hw⟩ := perfect (Fin k)
    obtain ⟨hp, hc, hsep⟩ := properties (Asym.Letters (Fin k))
    obtain ⟨he, hm⟩ := optimal (Fin k)
    refine ⟨Three (Asym.Letters (Fin k)), Two (Asym.Letters (Fin k)), inferInstance, inferInstance,
      inferInstance, inferInstance, w, test (Asym.Letters (Fin k)), ?_, ?_, hs, hp, hc, hsep,
      sound, he, hm, hw⟩
    · rw [dimension, cardinal, Fintype.card_fin]
    · rw [dimension, cardinal, Fintype.card_fin]

end LogRank.PPT.Wedge
