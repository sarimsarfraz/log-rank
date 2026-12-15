module
public import LogRank.SimpleDegree.Exceptional.TrialityModel
public import LogRank.SimpleDegree.Exceptional.Fixed
public import LogRank.SimpleDegree.Exceptional.G2

/-! Three fixed-field traces and the cyclic composition stabilizer. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


lemma triality_mem (σ : F →+* F) (g : SL(3,fixed σ)) :
    octAction (extend σ g) ∈ triality σ := by
  refine ⟨oct_norm_action _ ,?_⟩
  intro x y
  change octAction (extend σ g) (twistedProduct σ x y) =
    twistedProduct σ (octAction (extend σ g) x) (octAction (extend σ g) y)
  simp only [twistedProduct,oct_map_fixed,oct_conj_action,oct_mul_action]

def slToTriality (σ : F →+* F) : SL(3,fixed σ) →* triality σ :=
  (octAction.comp (extend σ)).codRestrict _ (triality_mem σ)

lemma slToTriality_injective (σ : F →+* F) : Function.Injective (slToTriality σ) :=
  fun _ _ h => extend_injective σ (oct_action_injective (congrArg Subtype.val h))

/-- The three traces of x, ax and a²x determine x if a lies outside
the fixed field. This argument also works in characteristic three. -/
theorem fixed_size_three [Finite F] (σ : F →+* F) (hσ : ∀ x, σ (σ (σ x)) = x) :
    Nat.card F ≤ Nat.card (fixed σ) ^ 3 := by
  rw [pow_succ,sq,← Nat.card_prod,← Nat.card_prod]
  by_cases hs : ∀ a, σ a = a
  · exact Nat.card_le_card_of_injective
      (fun x : F => (((⟨x,hs x⟩ : fixed σ),(0 : fixed σ)),(0 : fixed σ)))
      (fun _ _ h => congrArg (fun p : (fixed σ × fixed σ) × fixed σ => p.1.1.val) h)
  obtain ⟨a,ha⟩ := not_forall.mp hs
  have ha' : σ (σ a) ≠ a := fun h => ha ((congrArg σ h).symm.trans (hσ a))
  let tr (x : F) : fixed σ := ⟨x + σ x + σ (σ x),by
    change σ (x + σ x + σ (σ x)) = x + σ x + σ (σ x)
    rw [map_add,map_add,hσ]
    ring⟩
  let f (x : F) := ((tr x,tr (a*x)),tr (a^2*x))
  refine Nat.card_le_card_of_injective f ?_
  intro x y h
  have he (u v : F) (huv : tr u = tr v) : u + σ u + σ (σ u) = v + σ v + σ (σ v) :=
    congrArg Subtype.val huv
  have h₀ := he x y (congrArg (fun p => p.1.1) h)
  have h₁ := he (a*x) (a*y) (congrArg (fun p => p.1.2) h)
  have h₂ := he (a^2*x) (a^2*y) (congrArg (fun p => p.2) h)
  simp only [map_mul,map_pow] at h₁ h₂
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr ha'))
  linear_combination h₂ - (σ a + σ (σ a)) * h₁ + (σ a * σ (σ a)) * h₀

open Real

variable [Finite F] {S ι : Type} [Group S] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem triality_central_criteria (σ : F →+* F) (hσ : ∀ x, σ (σ (σ x)) = x)
    (p : triality σ →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (triality σ)) :
    ManySeparated S ∧ FewDifferences S :=
  linear_criteria (slToTriality σ) (slToTriality_injective σ)
    (fixed_size_three σ hσ) oct_dim (by decide) p hp hk

theorem triality_criteria (σ : F →+* F) (hσ : ∀ x, σ (σ (σ x)) = x) :
    ManySeparated (triality σ) ∧ FewDifferences (triality σ) :=
  triality_central_criteria σ hσ (MonoidHom.id _) Function.surjective_id (by simp)

theorem triality_cover (σ : F →+* F) (hσ : ∀ x, σ (σ (σ x)) = x)
    (p : triality σ →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center (triality σ))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 384 * log (2*(Fintype.card ι:ℝ))^2 := by
  have h := linear_order (slToTriality σ) (slToTriality_injective σ)
    (fixed_size_three σ hσ) oct_dim p hp hk ρ hi hu
  norm_num at h
  exact h

theorem triality_order (σ : F →+* F) (hσ : ∀ x, σ (σ (σ x)) = x)
    (ρ : triality σ →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (triality σ):ℝ) ≤ 384 * log (2*(Fintype.card ι:ℝ))^2 :=
  triality_cover σ hσ (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.Exceptional

