module

public import LogRank.Interaction.Clifford.Action

/-!
# Isotypic projections

A degree-weighted central character average acts as the identity on
each copy of its type and kills the other types. The formula makes
equivariance under conjugation explicit.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G A ι : Type} [Group G] [Fintype G] {H : Subgroup G}
  [Fintype A] [Fintype ι] [DecidableEq ι] (P : Table H A) (U : URep G ι)

def projection (a : A) : Matrix ι ι ℂ :=
  ((P.dim a:ℂ) / Fintype.card H) • ∑ h : H, P.chi a h • U.mat (h:G)⁻¹

theorem projection_inter (a : A) {b : A} {M}
    (hM : M ∈ (U.restrict H).inter (P.rep b)) :
    projection P U a * M = if a = b then M else 0 := by
  let z := (P.dim a:ℂ) / Fintype.card H
  have he : projection P U a * M = z • (M * P.block (P.chi a) b) := by
    rw [projection,Table.block,Matrix.smul_mul,Matrix.sum_mul,Matrix.mul_sum]
    refine congrArg (z • ·) (sum_congr rfl fun h _ => ?_)
    rw [Matrix.smul_mul,Matrix.mul_smul]
    exact congrArg (P.chi a h • ·) (((U.restrict H).mem_inter_iff _ _).mp hM h⁻¹)
  rw [he,P.block_scalar _ (P.rep a).chi_conj b,P.orth]
  by_cases hab : a = b
  · subst b
    have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ite_eq_left rfl,ite_eq_left rfl,Matrix.mul_smul,Matrix.mul_one,smul_smul]
    rw [show z * (Fintype.card H / (P.dim a : ℂ)) = 1 by
      unfold z
      field_simp [P.dim_ne a],one_smul]
  simp [hab]

theorem projection_ne {a : A} (ha : a ∈ types P U) : projection P U a ≠ 0 := by
  obtain ⟨M,hM,hn⟩ := inter_exists P (U.restrict H) ha
  have he := projection_inter P U a hM
  intro hz
  rw [ite_eq_left rfl,hz,Matrix.zero_mul] at he
  exact hn he.symm

theorem projection_trace (a : A) :
    (projection P U a).trace =
      (P.dim a:ℂ) * (P.multiplicity (U.restrict H) a:ℂ) := by
  have he : ∑ h : H, P.chi a h * (U.mat (h:G)⁻¹).trace =
      (Fintype.card H:ℂ) * (P.multiplicity (U.restrict H) a:ℂ) := by
    have h := congrArg (conj : ℂ → ℂ) ((U.restrict H).char_inner (P.rep a))
    rw [map_sum,map_mul,map_natCast,map_natCast] at h
    refine Eq.trans (sum_congr rfl fun g _ => ?_) h
    rw [map_mul,starRingEnd_self_apply,mul_comm,← URep.chi_inv]
    rfl
  rw [projection,Matrix.trace_smul,smul_eq_mul,Matrix.trace_sum]
  simp only [Matrix.trace_smul,smul_eq_mul]
  rw [he]
  have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

@[simp] theorem projection_adjoint (a : A) :
    (projection P U a)ᴴ = projection P U a := by
  rw [projection,Matrix.conjTranspose_smul,Complex.star_def,map_div₀,map_natCast,map_natCast,
    Matrix.conjTranspose_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_
  change _ = P.chi a h⁻¹ • U.mat ((h⁻¹:H):G)⁻¹
  rw [Matrix.conjTranspose_smul,Complex.star_def,← (P.rep a).chi_inv,
    ← U.inv,H.coe_inv]

theorem sum_projection : ∑ a, projection P U a = 1 := by
  have haux (h : H) :
      ∑ a, (((P.dim a : ℂ) / Fintype.card H) * P.chi a h) =
        P.regular h / (Fintype.card H : ℂ) := by
    rw [Table.regular,Table.combine,sum_div]
    exact sum_congr rfl fun a _ => by ring
  simp only [projection,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,haux,P.regular_eq]
  have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [ite_div,hh]

variable [H.Normal]

theorem projection_move (g : G) (a : A) :
    U.mat g * projection P U a = projection P U (act P g a) * U.mat g := by
  rw [projection,projection,dim_act,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  refine Fintype.sum_equiv (conjH H g).toEquiv _ _ fun h => ?_
  change _ = P.chi (act P g a) (conjH H g h) • U.mat (conjH H g h:G)⁻¹ * U.mat g
  rw [chi_act,map_inv (conjH H),MulAut.inv_apply_self,Matrix.smul_mul,Matrix.mul_smul,
    ← map_mul,← map_mul,conjH_apply,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_right]

end LogRank.Interaction.Clifford
