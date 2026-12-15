module
public import LogRank.Interaction.Solvable.Primitive

/-!
# Passing the primitive action to its faithful image

Every abelian normal subgroup acts by scalars. The image of those
scalars is a finite cyclic group, so one eigenvalue order bounds the
whole subgroup.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open GroupEntropy Module Real
open scoped Classical InnerProductSpace

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U : Action G E)

abbrev imageGroup := U.ρ.toHomUnits.range

abbrev project : G →* imageGroup U := U.ρ.toHomUnits.rangeRestrict

lemma project_surj : Function.Surjective (project U) := MonoidHom.rangeRestrict_surjective _

def faithful : Action (imageGroup U) E where
  ρ := (Units.coeHom _).comp (imageGroup U).subtype
  adj h x y := by
    obtain ⟨g,rfl⟩ := project_surj U h
    rw [← map_inv]
    exact U.adj g x y

lemma faithful_injective : Function.Injective (faithful U).ρ :=
  fun _ _ h => Subtype.ext (Units.ext h)

def EigenBound (R : ℕ) : Prop :=
  ∀ g : G, ∀ c : ℂ, ∀ v : E, v ≠ 0 → U.ρ g v = c • v → orderOf c ≤ R

variable {U} {R : ℕ}

lemma Primitive.faithful (h : Primitive U) : Primitive (faithful U) := by
  intro W hw he
  exact h W hw fun g => he (project U g)

lemma EigenBound.faithful (h : EigenBound U R) : EigenBound (faithful U) R := by
  intro g
  obtain ⟨k,rfl⟩ := project_surj U g
  exact h k

variable [FiniteDimensional ℂ E]

lemma coords_inj (hu : Function.Injective U.ρ) : Function.Injective U.coords.mat := by
  intro x y he
  exact hu ((LinearMap.toMatrixAlgEquiv (stdOrthonormalBasis ℂ E).toBasis).injective he)

variable [Nontrivial E]

lemma scalar_character (hu : Function.Injective U.ρ) (h : Primitive U)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] :
    ∃ χ : N →* ℂ, Function.Injective χ ∧ ∀ n : N, ∀ v : E, U.ρ n v = χ n • v := by
  obtain ⟨c,hc⟩ := h.scalar N
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  have h₁ : c 1 = 1 := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← hc, Subgroup.coe_one, apply_one, one_smul]
  have hm (x y : N) : c (x*y) = c x * c y := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← hc, Subgroup.coe_mul, apply_mul, hc, hc, mul_smul]
  refine ⟨⟨⟨c,h₁⟩,hm⟩, ?_, hc⟩
  intro x y he
  change c x = c y at he
  exact Subtype.ext (hu (LinearMap.ext fun w => by rw [hc, hc, he]))

variable [Finite G]

lemma scalar_size (hu : Function.Injective U.ρ) (h : Primitive U) (he : EigenBound U R)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] : Nat.card N ≤ R := by
  obtain ⟨χ,hχ,hc⟩ := scalar_character hu h N
  let f := χ.toHomUnits
  let : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have hi : Function.Injective f.rangeRestrict := by
    intro x y e
    exact hχ (congrArg (fun z : f.range => z.val.val) e)
  let : IsCyclic N := isCyclic_of_injective f.rangeRestrict hi
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  rw [← hg, ← orderOf_injective χ hχ]
  exact he _ _ _ hv (hc g v)

lemma primitive_image [Group.IsSolvable G] (h : Primitive U) (he : EigenBound U R) :
    log (Nat.card (imageGroup U) : ℝ) ≤ orderCost (log (R:ℝ)) (finrank ℂ E) := by
  let : Finite (imageGroup U) := Finite.of_surjective _ (project_surj U)
  let : Group.IsSolvable (imageGroup U) := Group.isSolvable_of_surjective (project_surj U)
  have hc (N : Subgroup (imageGroup U)) (hn : N.Normal) (hn' : IsMulCommutative N) :
      log (Nat.card N : ℝ) ≤ log (R:ℝ) :=
    log_mono_nat Nat.card_pos (scalar_size (faithful_injective U) h.faithful he.faithful N)
  simpa only [Fintype.card_fin] using
    order_bound (faithful U).coords (coords_inj (faithful_injective U)) hc

end LogRank.Interaction.Solvable
