module

public import LogRank.Ramsey

/-! Transport the finite obstruction to any ambient coordinate set.
A repartition of two edges in the embedded copies stays in those copies. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank

/-- Additional coordinates in the ambient space cannot evade the finite
obstruction, even when some edges of the family use those coordinates. -/
theorem ramsey_embedded (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, 0 < N ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (φ : (Fin N × Fin k) ↪ I)
      (E : Finset (Finset I)) (z : Finset I → ℂ),
    (∀ e ∈ E, e.card = k ∧ ‖z e‖ = 1) →
    (∀ i : Fin N, (univ.image fun j : Fin k => φ (i,j)) ∈ E) →
    (∀ e ∈ E, ∀ f ∈ E, Disjoint e f →
      ∃ a ∈ E, ∃ b ∈ E, Disjoint a b ∧ a ∪ b = e ∪ f ∧
        1 ≤ ‖z e * z f - z a * z b‖) → False := by
  obtain ⟨N, hN, h⟩ := ramsey_obstruction k hk
  refine ⟨N, hN, ?_⟩
  intro I _ _ φ E z hE hcopy hswap
  let F := univ.filter fun e : Finset (Fin N × Fin k) => e.map φ ∈ E
  have mem (e) : e ∈ F ↔ e.map φ ∈ E := by simp [F]
  apply h F (fun e => z (e.map φ))
  · intro e he
    simpa only [card_map] using hE _ ((mem e).mp he)
  · intro i
    rw [mem, map_eq_image, image_image]
    exact hcopy i
  · intro e he f hf hd
    obtain ⟨a, ha, b, hb, hd', hu, hsep⟩ :=
      hswap _ ((mem e).mp he) _ ((mem f).mp hf) ((disjoint_map φ).mpr hd)
    rw [← map_union] at hu
    have hab : a ∪ b ⊆ (e ∪ f).map φ := hu.subset
    obtain ⟨a', _, rfl⟩ := subset_map_iff.mp (subset_union_left.trans hab)
    obtain ⟨b', _, rfl⟩ := subset_map_iff.mp (subset_union_right.trans hab)
    rw [← map_union] at hu
    exact ⟨a', (mem _).mpr ha, b', (mem _).mpr hb, (disjoint_map φ).mp hd',
      map_inj.mp hu, hsep⟩

end LogRank
