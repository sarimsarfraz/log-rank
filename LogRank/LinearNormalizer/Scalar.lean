module
public import LogRank.LinearNormalizer.Spec
public import LogRank.Sections.Single
public import LogRank.UnitaryBasis

/-! An isotypic action of an abelian normal subgroup is scalar. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ} {r : ℕ} {B : ℝ}


open Interaction.Clifford
open scoped ComplexOrder

omit [Fintype D] in
lemma scalar_unit {g : D} {z : ℂ} (h : U.mat g = z • 1) : z * conj z = 1 := by
  have he : U.mat g * U.mat g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [U.inv,h,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul] at he
  obtain ⟨i⟩ := ‹Nonempty δ›
  have hi := congrArg (fun M : Matrix δ δ ℂ => M i i) he
  simpa using hi

omit [Fintype D] [Nonempty δ] in
lemma scalar_of_trace {g : D} {z : ℂ} (hz : z * conj z = 1)
    (h : U.chi g = z * U.chi 1) : U.mat g = z • 1 := by
  have hi : U.chi g⁻¹ = conj z * U.chi 1 := by
    rw [U.chi_inv,h,map_mul,U.chi_one,map_natCast]
  have he : U.mat g * U.mat g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  simp only [URep.chi,map_one] at h hi
  apply sub_eq_zero.mp
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,← U.inv,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,he,Matrix.mul_one,
    Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,h,hi]
  rw [sub_self,mul_zero,sub_zero,← mul_assoc,hz,one_mul,sub_self]

lemma Primitive.scalar (h : Primitive U) (N : Subgroup D) [N.Normal] [IsMulCommutative N]
    (x : N) : ∃ z : ℂ, U.mat x = z • 1 := by
  obtain ⟨k,⟨P⟩⟩ := table_exists N
  obtain ⟨a,ha⟩ := types_nonempty P U
  obtain ⟨z,hz⟩ := P.schur a ((P.rep a).mat x) (by
    intro y
    rw [← map_mul,← map_mul,mul_comm' y x])
  have : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos a⟩⟩
  refine ⟨z,scalar_of_trace (U := U.restrict N) (g := x) (scalar_unit hz) ?_⟩
  rw [P.decompose,Table.combine,Table.combine,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : 0 < P.multiplicity (U.restrict N) b
  · have he := card_le_one.mp (h N _ P) b ((mem_types _ _ _).mpr hb) a ha
    subst b
    simp only [Table.chi,URep.chi,hz,Matrix.trace_smul,map_one,smul_eq_mul]
    ring
  simp [Nat.eq_zero_of_not_pos hb]

end LogRank.LinearNormalizer
