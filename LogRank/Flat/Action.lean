module
public import LogRank.Flat.Frame
public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Extending commuting shifts to an integer action

The finiteness of the coordinate set is used in forming the product of
the commuting transformations. Negative powers use their actual linear
inverses.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Module
open scoped Classical

abbrev Action (ι E : Type) [AddCommGroup E] [Module ℝ E] :=
  (ι → ℤ) →+ Additive (E ≃ₗ[ℝ] E)

variable {ι E : Type} [AddCommGroup E] [Module ℝ E]

def act (T : Action ι E) (a : ι → ℤ) : E ≃ₗ[ℝ] E := (T a).toMul

lemma act_zero (T : Action ι E) (x : E) : act T 0 x = x := by
  unfold act
  rw [map_zero]
  rfl

lemma act_add (T : Action ι E) (a b : ι → ℤ) (x : E) :
    act T (a+b) x = act T a (act T b x) := by
  unfold act
  rw [map_add]
  rfl

theorem commuting_action [Fintype ι] (D : ι → E ≃ₗ[ℝ] E) (h : ∀ i j, Commute (D i) (D j)) :
    ∃ T : Action ι E, ∀ i, act T (unit i) = D i := by
  let e (i : ι) := Additive.ofMul (D i)
  let φ (i : ι) := zmultiplesHom _ (e i)
  have he (i j : ι) : AddCommute (e i) (e j) := h i j
  have hc : Pairwise fun i j => ∀ m n, AddCommute (φ i m) (φ j n) :=
    fun i j _ m n => (he i j).zsmul_zsmul m n
  refine ⟨AddMonoidHom.noncommPiCoprod (N := fun _ => ℤ) φ hc,fun i => ?_⟩
  unfold act unit
  rw [AddMonoidHom.noncommPiCoprod_single]
  change (1 • e i : Additive (E ≃ₗ[ℝ] E)).toMul = _
  rw [one_smul]
  rfl

/-- All translates of a single coefficient lie in the image of a
linear map out of the representation space. -/
theorem coefficient_rank [Module.Finite ℝ E] (T : Action ι E) (v : E) (ℓ : E →ₗ[ℝ] ℝ) :
    RankLE (fun z => ℓ (act T z v)) (finrank ℝ E) := by
  let B : E →ₗ[ℝ] (ι → ℤ) → ℝ := LinearMap.pi fun z => ℓ.comp (act T z).toLinearMap
  refine rankLE_of_mem B.finrank_range_le fun a => ⟨act T a v,?_⟩
  funext z
  change ℓ (act T z (act T a v)) = ℓ (act T (a+z) v)
  rw [← act_add,add_comm]

end LogRank.Flat
