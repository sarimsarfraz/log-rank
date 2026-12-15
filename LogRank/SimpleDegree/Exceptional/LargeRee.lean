module
public import LogRank.SimpleDegree.Exceptional.Ree.Dilation
public import LogRank.SimpleDegree.DilationDifference
public import LogRank.SimpleDegree.Separation

/-! Large Ree fixed groups and arbitrary central quotients. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F] [Finite F] [CharP F 2] {m : ℕ} (hq : Nat.card F = 2^(2*m+1))


open Ree SimpleDegree Real

variable {S ι : Type} [Group S] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem large_ree_size : Nat.card (largeReeGroup F m) ≤ Nat.card F ^ 676 := by
  have he : Function.Injective (fun x : largeReeGroup F m => x.val.val) :=
    fun _ _ h => Subtype.ext (Units.ext h)
  have h := matrix_size _ he
  rw [Fintype.card_fin,show (26:ℕ)^2 = 676 by decide] at h
  exact h

include hq

theorem large_ree_central_criteria
    (p : largeReeGroup F m →* S) (hp : Function.Surjective p)
    (hk : p.ker ≤ center (largeReeGroup F m)) :
    ManySeparated S ∧ FewDifferences S := by
  let _ := Finite.of_surjective _ hp
  have hs := (Nat.card_le_card_of_surjective p hp).trans large_ree_size
  have hz : p (upper hq 1) ≠ 1 :=
    fun h => upper_not_central hq (hk (MonoidHom.mem_ker.mpr h))
  exact ⟨dilation_separation (upper hq) (upper_add hq) _ square_injective
    (Ree.diagonal hq) (move_upper hq) p hz (by rw [Nat.card_units];omega) hs (by decide),
    dilation_differences (upper hq) (upper_add hq) _ square_injective
    (Ree.diagonal hq) (move_upper hq) p hz hs (by decide)⟩

theorem large_ree_criteria :
    ManySeparated (largeReeGroup F m) ∧ FewDifferences (largeReeGroup F m) :=
  large_ree_central_criteria hq (MonoidHom.id _) Function.surjective_id (by simp)

theorem large_ree_cover
    (p : largeReeGroup F m →* S) (hp : Function.Surjective p)
    (hk : p.ker ≤ center (largeReeGroup F m))
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 1352 * log (2*(Fintype.card ι:ℝ))^2 := by
  have h := dilation_order (upper hq) (upper_add hq) (upper_injective hq) _ square_injective
    (Ree.diagonal hq) (move_upper hq) large_ree_size p hp hk ρ hi hu
  norm_num at h
  exact h

theorem large_ree_order
    (ρ : largeReeGroup F m →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (largeReeGroup F m):ℝ) ≤ 1352 * log (2*(Fintype.card ι:ℝ))^2 :=
  large_ree_cover hq (MonoidHom.id _) Function.surjective_id (by simp) ρ hi hu

end LogRank.Exceptional

