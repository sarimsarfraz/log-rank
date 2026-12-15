module
public import LogRank.SimpleDegree.Size

/-! Order bounds for special and projective special linear groups. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {n F ι : Type} [Fintype n] [DecidableEq n] [Field F] [Fintype ι] [DecidableEq ι]

open Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable [Finite F] [Nonempty ι]

/-- A single detected transvection gives the estimate, so the result
also applies after restriction from an ambient group. -/
theorem ambient_bound (U : URep (Matrix.SpecialLinearGroup n F) ι)
    {i j : n} (hij : i ≠ j) (hz : U.mat (transvection hij 1) ≠ 1) :
    (Fintype.card n:ℝ)^2 * log (Nat.card F:ℝ) ≤
      18 * log (2*(Fintype.card ι:ℝ))^2 := by
  let _ : Nontrivial n := ⟨i,j,hij⟩
  refine size_log (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) ?_
    Fintype.card_pos (torus_degree U hij hz) (column_degree U hij hz)
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

theorem sl_order_at (U : URep (Matrix.SpecialLinearGroup n F) ι)
    {i j : n} (hij : i ≠ j) (hz : U.mat (transvection hij 1) ≠ 1) :
    log (Nat.card (Matrix.SpecialLinearGroup n F):ℝ) ≤
      18 * log (2*(Fintype.card ι:ℝ))^2 := by
  refine (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr sl_size)).trans ?_
  rw [Nat.cast_pow,log_pow,Nat.cast_pow]
  exact ambient_bound U hij hz

/-- A version with the hypotheses written directly in terms of matrices. -/
theorem sl_order (hn : 2 ≤ Fintype.card n)
    (ρ : Matrix.SpecialLinearGroup n F →* Matrix ι ι ℂ)
    (hi : Function.Injective ρ) (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (Matrix.SpecialLinearGroup n F):ℝ) ≤
      18 * log (2*(Fintype.card ι:ℝ))^2 := by
  have := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨i,j,hij⟩ := exists_pair_ne n
  refine sl_order_at ⟨ρ,hu⟩ hij (fun he => ?_)
  have ht := (map_eq_one_iff _ hi).mp he
  exact one_ne_zero ((transvection_mem_center_iff hij (1:F)).mp
    (ht.symm ▸ Subgroup.one_mem _))

/-- The center contains no transvection with nonzero coefficient. -/
theorem psl_order (hn : 2 ≤ Fintype.card n)
    (ρ : Matrix.ProjectiveSpecialLinearGroup n F →* Matrix ι ι ℂ)
    (hi : Function.Injective ρ) (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card (Matrix.ProjectiveSpecialLinearGroup n F):ℝ) ≤
      18 * log (2*(Fintype.card ι:ℝ))^2 := by
  let p := QuotientGroup.mk' (center (Matrix.SpecialLinearGroup n F))
  have := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨i,j,hij⟩ := exists_pair_ne n
  let V : URep (Matrix.SpecialLinearGroup n F) ι :=
    ⟨ρ.comp p,fun x => by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,map_inv,hu]⟩
  refine (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective p (QuotientGroup.mk'_surjective _)))).trans
      (sl_order_at V hij fun he => ?_)
  have ht : p (transvection hij 1) = 1 := (map_eq_one_iff ρ hi).mp he
  exact one_ne_zero ((transvection_mem_center_iff hij (1:F)).mp
    ((QuotientGroup.eq_one_iff _).mp ht))

end LogRank.SimpleDegree
