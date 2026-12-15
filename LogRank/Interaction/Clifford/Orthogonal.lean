module

public import LogRank.Interaction.Clifford.Transitive

/-!
# Orthogonality and support of the isotypic projections

Multiplication of the character averages is controlled by convolution.
The resulting orthogonal family consists of nonzero projections
precisely on the types occurring in the restriction.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

section Convolution
variable {H A : Type} [Group H] [Fintype H] [Fintype A] (P : Table H A)

theorem char_convolution (a b : A) (x : H) :
    ∑ h, P.chi a h * P.chi b (x*h⁻¹) =
      ((if a = b then (Fintype.card H:ℂ) else 0) / (P.dim b:ℂ)) * P.chi b x := by
  have he := congrArg (fun M => ((P.rep b).mat x * M).trace)
    (P.block_scalar (P.chi a) (P.rep a).chi_conj b)
  rw [P.orth] at he
  rw [Table.block,Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.mul_one,
    Matrix.trace_smul,smul_eq_mul] at he
  refine Eq.trans (sum_congr rfl fun h _ => ?_) he
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,← map_mul]
  rfl
end Convolution

variable {G A ι : Type} [Group G] [Fintype G] {H : Subgroup G}
  [Fintype A] [Fintype ι] [DecidableEq ι] (P : Table H A) (U : URep G ι)

lemma avg_product (a b : A) :
    (∑ h : H, P.chi a h • U.mat (h:G)⁻¹) *
      (∑ k : H, P.chi b k • U.mat (k:G)⁻¹) =
        ((if a = b then (Fintype.card H:ℂ) else 0) / (P.dim b:ℂ)) •
          (∑ x : H, P.chi b x • U.mat (x:G)⁻¹) := by
  rw [Matrix.sum_mul]
  have he (h : H) :
      P.chi a h • U.mat (h:G)⁻¹ * (∑ k : H, P.chi b k • U.mat (k:G)⁻¹) =
        ∑ x : H, (P.chi a h * P.chi b (x*h⁻¹)) • U.mat (x:G)⁻¹ := by
    rw [Matrix.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => ?_
    change _ = (P.chi a h * P.chi b (k*h*h⁻¹)) • U.mat ((k*h:H):G)⁻¹
    rw [mul_inv_cancel_right,H.coe_mul,mul_inv_rev,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,← map_mul]
  simp only [he]
  rw [sum_comm]
  simp only [← Finset.sum_smul,char_convolution,Finset.smul_sum,smul_smul]

theorem projection_mul (a b : A) :
    projection P U a * projection P U b = if a = b then projection P U b else 0 := by
  rw [projection,projection,Matrix.smul_mul,Matrix.mul_smul,avg_product]
  by_cases hab : a = b
  · subst b
    have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ite_eq_left rfl,ite_eq_left rfl,smul_smul _ (Fintype.card H / (P.dim a : ℂ)),
      show ((P.dim a:ℂ)/Fintype.card H) * (Fintype.card H / (P.dim a : ℂ)) = 1 by
        field_simp [P.dim_ne a],one_smul]
  simp [hab]

@[simp] theorem projection_sq (a : A) : projection P U a * projection P U a = projection P U a :=
  (projection_mul P U a a).trans (ite_eq_left rfl)

theorem projection_orthogonal {a b : A} (h : a ≠ b) :
    projection P U a * projection P U b = 0 := (projection_mul P U a b).trans (ite_eq_right h)

open scoped ComplexOrder in
theorem projection_zero {a : A} (ha : a ∉ types P U) : projection P U a = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff,projection_adjoint,projection_sq,
    projection_trace]
  rw [mem_types,not_lt,Nat.le_zero] at ha
  rw [ha,Nat.cast_zero,mul_zero]

theorem projection_ne_iff (a : A) : projection P U a ≠ 0 ↔ a ∈ types P U :=
  ⟨fun h => by_contra fun ha => h (projection_zero P U ha),projection_ne P U⟩

theorem sum_projection_types : ∑ a ∈ types P U, projection P U a = 1 := by
  refine Eq.trans (sum_subset (subset_univ _) fun a _ ha => projection_zero P U ha)
    (sum_projection P U)

theorem sum_projection_subtype : ∑ a : ↥(types P U), projection P U a = 1 := by
  rw [Finset.sum_coe_sort, sum_projection_types]

end LogRank.Interaction.Clifford
