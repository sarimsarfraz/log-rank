module

public import LogRank.ComponentVector.Image

/-!
# Small vector orbits from bounds on the simple sections
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentVector
open GroupEntropy Interaction.Solvable Interaction.Clifford Module Real
open scoped Classical InnerProductSpace Matrix

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Action G E}

variable {B : ℝ} [Finite G]

/-- Pass to a minimal orthogonal block, take a unit vector there, and pay the
index of its stabilizer when moving back to the ambient representation. -/
theorem action_vector [Nontrivial E] {R : ℕ} (hs : Sections.Small G B) (hb : 1 ≤ B)
    (he : EigenBound U R) :
    ∃ v : E, ‖v‖ = 1 ∧ log (Nat.card (vecOrbit U v) : ℝ) ≤
      log (finrank ℂ E) + Sections.cost (log R) B (4 * log (finrank ℂ E)) (finrank ℂ E) := by
  obtain ⟨W, hw, hblock, hp⟩ := exists_block U
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  let i : Fin (finrank ℂ W) := ⟨0, finrank_pos⟩
  let v := stdOrthonormalBasis ℂ W i
  refine ⟨v, (stdOrthonormalBasis ℂ W).norm_eq_one i, ?_⟩
  have h₀ : 0 < Nat.card (vecOrbit U (v:E)) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨_, 1, rfl⟩⟩, Set.finite_range _⟩
  have h₁ := log_mono_nat h₀ (orbit_part_le U W v)
  have h₂ := log_mono_nat Subgroup.index_pos (block_index U W hw hblock)
  have h₃ := (image_size hp (he.part W) (hs.subgroup _) hb).trans
    (size_mono R hb finrank_pos W.finrank_le)
  let _ : Finite (imageGroup (part U W)) := Finite.of_surjective _ (project_surj _)
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr Subgroup.index_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h₁
  exact h₁.trans (add_le_add h₂ h₃)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem small_unit_vector (U : URep G ι) (R : ℕ) (hs : Sections.Small G B) (hb : 1 ≤ B)
    (he : ∀ (g : G) (c : ℂ) (v : ι → ℂ), v ≠ 0 → U.mat g *ᵥ v = c • v → orderOf c ≤ R) :
    ∃ v : ι → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      log (Nat.card (Nilpotent.orbit U v) : ℝ) ≤
        log (Fintype.card ι) + Sections.cost (log R) B (4 * log (Fintype.card ι)) (Fintype.card ι) := by
  have ha : EigenBound (spaceAction U) R := by
    intro g c v hv h
    exact he g c v.ofLp (mt (WithLp.ofLp_eq_zero 2).mp hv) (congrArg WithLp.ofLp h)
  obtain ⟨v,hv,hc⟩ := action_vector hs hb ha
  refine ⟨v.ofLp, by rw [WithLp.toLp_ofLp, hv], ?_⟩
  have heq : Nat.card (Nilpotent.orbit U v.ofLp) = Nat.card (vecOrbit (spaceAction U) v) := by
    change Nat.card (Set.range fun g => ((spaceAction U).ρ g v).ofLp) = _
    rw [Set.range_comp' WithLp.ofLp (fun g => (spaceAction U).ρ g v)]
    exact (Nat.card_congr (Equiv.Set.image _ _ (WithLp.ofLp_injective 2))).symm
  rw [heq]
  rwa [finrank_euclideanSpace] at hc

end LogRank.ComponentVector
