module
public import LogRank.Interaction.Solvable.Image

/-!
# A small vector orbit for solvable groups

In a minimal orthogonal block, the primitive action has small faithful
image. On returning to the ambient space the orbit grows by at most
the index of the block stabilizer. The proof works equally well for
reducible and nonfaithful representations.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open GroupEntropy Module Real
open scoped Classical InnerProductSpace Matrix

variable {G E ι : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : Action G E} {R : ℕ}

def vectorCost (R d : ℕ) : ℝ := log (d:ℝ) + orderCost (log (R:ℝ)) d

lemma orderCost_mono {B : ℝ} {d n : ℕ} (hb : 0 ≤ B) (hd : 0 < d) (hle : d ≤ n) :
    orderCost B d ≤ orderCost B n := by
  have hi := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (log_mono_nat hd hle)
      (show (0:ℝ) ≤ 4 by norm_num))) hb
  have hp : 0 ≤ B * (1 + 4 * log (d:ℝ)) :=
    mul_nonneg hb (by linarith only [log_natCast_nonneg d])
  exact add_le_add hi (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hi _) (by norm_num))

section Blocks
variable [Finite G]

lemma EigenBound.part (he : EigenBound U R) (W : Submodule ℂ E) : EigenBound (part U W) R := by
  intro g c v hv h
  exact he g c v (fun h => hv (Subtype.ext h)) (congrArg Subtype.val h)

def vecOrbit (U : Action G E) (v : E) := Set.range (fun g => U.ρ g v)

lemma orbit_part_le (U : Action G E) (W : Submodule ℂ E) (v : W) :
    Nat.card (vecOrbit U (v:E)) ≤
      (stabilizer U W).index * Nat.card (imageGroup (part U W)) := by
  let A := part U W
  let : Finite (imageGroup A) := Finite.of_surjective _ (project_surj A)
  let F (p : (G ⧸ stabilizer U W) × imageGroup A) : vecOrbit U (v : E) :=
    ⟨U.ρ p.1.out ((faithful A).ρ p.2 v : E), by
      obtain ⟨k,hk⟩ := project_surj A p.2
      rw [← hk]
      exact ⟨p.1.out * k, apply_mul U p.1.out k v⟩⟩
  have hs : Function.Surjective F := by
    rintro ⟨_,g,rfl⟩
    let i : G ⧸ stabilizer U W := QuotientGroup.mk g
    let k : stabilizer U W := ⟨i.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq i)⟩
    refine ⟨(i,project A k), Subtype.ext ?_⟩
    change U.ρ i.out (U.ρ (i.out⁻¹ * g) v) = U.ρ g v
    rw [← apply_mul, mul_inv_cancel_left]
  have hc := Nat.card_le_card_of_surjective F hs
  rw [Nat.card_prod, ← Subgroup.index_eq_card] at hc
  exact hc

variable [Group.IsSolvable G] [FiniteDimensional ℂ E] [Nontrivial E]

theorem action_vector (he : EigenBound U R) :
    ∃ v : E, ‖v‖ = 1 ∧ log (Nat.card (vecOrbit U v) : ℝ) ≤ vectorCost R (finrank ℂ E) := by
  obtain ⟨W, hw, hb, hp⟩ := exists_block U
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  let i : Fin (finrank ℂ W) := ⟨0, finrank_pos⟩
  let v := stdOrthonormalBasis ℂ W i
  refine ⟨v, (stdOrthonormalBasis ℂ W).norm_eq_one i, ?_⟩
  have h₀ : 0 < Nat.card (vecOrbit U (v:E)) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨_, 1, rfl⟩⟩, Set.finite_range _⟩
  have h₁ := log_mono_nat h₀ (orbit_part_le U W v)
  have h₂ := log_mono_nat Subgroup.index_pos (block_index U W hw hb)
  have h₃ := (primitive_image hp (he.part W)).trans
    (orderCost_mono (log_natCast_nonneg R) finrank_pos W.finrank_le)
  let : Finite (imageGroup (part U W)) := Finite.of_surjective _ (project_surj _)
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr Subgroup.index_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h₁
  exact h₁.trans (add_le_add h₂ h₃)

end Blocks

variable [Fintype ι] [DecidableEq ι]

def spaceAction (U : URep G ι) : Action G (EuclideanSpace ℂ ι) where
  ρ :=
    { toFun := fun g => Matrix.toEuclideanLin (U.mat g)
      map_one' := by
        apply LinearMap.ext
        intro v
        apply WithLp.ofLp_injective 2
        change U.mat 1 *ᵥ v.ofLp = v.ofLp
        rw [map_one, Matrix.one_mulVec]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        apply WithLp.ofLp_injective 2
        change U.mat (g*h) *ᵥ v.ofLp = U.mat g *ᵥ (U.mat h *ᵥ v.ofLp)
        rw [map_mul, Matrix.mulVec_mulVec] }
  adj g x y := by
    change ⟪Matrix.toEuclideanLin (U.mat g) x, y⟫_ℂ =
      ⟪x, Matrix.toEuclideanLin (U.mat g⁻¹) y⟫_ℂ
    rw [U.inv, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

variable [Finite G] [Group.IsSolvable G] [Nonempty ι]

theorem small_unit_vector (U : URep G ι) (R : ℕ)
    (he : ∀ (g : G) (c : ℂ) (v : ι → ℂ), v ≠ 0 → U.mat g *ᵥ v = c • v → orderOf c ≤ R) :
    ∃ v : ι → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      log (Nat.card (Nilpotent.orbit U v) : ℝ) ≤ vectorCost R (Fintype.card ι) := by
  have ha : EigenBound (spaceAction U) R := by
    intro g c v hv h
    exact he g c v.ofLp (mt (WithLp.ofLp_eq_zero 2).mp hv) (congrArg WithLp.ofLp h)
  obtain ⟨v,hv,hc⟩ := action_vector ha
  refine ⟨v.ofLp, by rw [WithLp.toLp_ofLp, hv], ?_⟩
  have heq : Nat.card (Nilpotent.orbit U v.ofLp) = Nat.card (vecOrbit (spaceAction U) v) := by
    change Nat.card (Set.range fun g => ((spaceAction U).ρ g v).ofLp) = _
    rw [Set.range_comp' WithLp.ofLp (fun g => (spaceAction U).ρ g v)]
    exact (Nat.card_congr (Equiv.Set.image _ _ (WithLp.ofLp_injective 2))).symm
  rw [heq]
  rwa [finrank_euclideanSpace] at hc

theorem small_vector (U : URep G ι) (R : ℕ)
    (he : ∀ (g : G) (c : ℂ) (v : ι → ℂ), v ≠ 0 → U.mat g *ᵥ v = c • v → orderOf c ≤ R) :
    ∃ v : ι → ℂ, v ≠ 0 ∧
      log (Nat.card (Nilpotent.orbit U v) : ℝ) ≤ vectorCost R (Fintype.card ι) := by
  obtain ⟨v,hv,hc⟩ := small_unit_vector U R he
  exact ⟨v, fun h => by simp [h] at hv, hc⟩

end LogRank.Interaction.Solvable
