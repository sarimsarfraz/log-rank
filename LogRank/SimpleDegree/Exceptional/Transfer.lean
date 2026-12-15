module
public import LogRank.SimpleDegree.SLDilation

/-! Order, separation, and single-class differences from a three-dimensional block. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F k V S : Type} [Field F] [Field k] [AddCommGroup V] [Module F V] [Group S]


open SimpleDegree Real

variable [Finite F] [Module.Finite F V]

def coordinates (g : V ≃ₗ[F] V) :
    Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) F :=
  LinearMap.toMatrix (Module.finBasis F V) (Module.finBasis F V) g.toLinearMap

omit [Finite F] in
lemma coordinates_injective : Function.Injective (coordinates (F := F) (V := V)) :=
  fun _ _ h => LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix
    (Module.finBasis F V) (Module.finBasis F V)).injective h)

theorem linear_finite (H : Subgroup (V ≃ₗ[F] V)) : Finite H :=
  Finite.of_injective _ (coordinates_injective.comp (Subtype.val_injective (p := (· ∈ H))))

theorem linear_size (H : Subgroup (V ≃ₗ[F] V)) :
    Nat.card H ≤ Nat.card F ^ (Module.finrank F V)^2 := by
  have h := matrix_size (fun g : H => coordinates g.val)
    (coordinates_injective.comp Subtype.val_injective)
  simpa only [Fintype.card_fin] using h

variable [Finite k] {m n : ℕ}

/-- The field k may be a subfield or simply a field of suitable
cardinality. This treats both split and twisted models. -/
theorem linear_criteria {H : Subgroup (V ≃ₗ[F] V)}
    (e : SL(3,k) →* H) (he : Function.Injective e)
    (hs : Nat.card F ≤ Nat.card k ^ m) (hn : Module.finrank F V = n)
    (hm : m * n^2 ≤ 125000)
    (p : H →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center H) :
    ManySeparated S ∧ FewDifferences S := by
  let _ := linear_finite H
  have hb := (linear_size H).trans (Nat.pow_le_pow_left hs _)
  rw [hn,← pow_mul] at hb
  exact cover_three e he p hp hk hb hm

open Matrix.SpecialLinearGroup

theorem linear_order {H : Subgroup (V ≃ₗ[F] V)}
    (e : SL(3,k) →* H) (he : Function.Injective e)
    (hs : Nat.card F ≤ Nat.card k ^ m) (hn : Module.finrank F V = n)
    (p : H →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center H)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 2*(m:ℝ)*(n:ℝ)^2 * log (2*(Fintype.card ι:ℝ))^2 := by
  let _ := linear_finite H
  let _ := Finite.of_surjective _ hp
  have hb := (linear_size H).trans (Nat.pow_le_pow_left hs _)
  rw [hn,← pow_mul] at hb
  have hij : (0 : Fin 3) ≠ 1 := by decide
  have hik : (0 : Fin 3) ≠ 2 := by decide
  have hjk : (1 : Fin 3) ≠ 2 := by decide
  have hroot : p (e (transvection hij 1)) ≠ 1 :=
    fun h => not_central e he hij (hk (MonoidHom.mem_ker.mpr h))
  let u := transvection (F := k) hij
  let f := p.comp e
  have h := dilation_degree (G := S) ⟨ρ,hu⟩ (f ∘ u)
    (by intro x y; simp [u,transvection_add])
    (fun hz => hroot ((map_eq_one_iff ρ hi).mp hz))
    (Units.val : kˣ → k) Units.val_injective
    (fun c : kˣ => f (diag2n hjk (c:k) c.ne_zero))
    (by intro c t; simp [u,← map_mul,sl_dilation hij hik hjk])
  rw [Nat.card_units] at h
  have hl := log_dilation Fintype.card_pos h Nat.card_pos
    ((Nat.card_le_card_of_surjective _ hp).trans hb)
  simpa [Nat.cast_mul,Nat.cast_pow,mul_assoc] using hl

end LogRank.Exceptional
