module
public import LogRank.Interaction.Solvable.Core
public import LogRank.Interaction.Clifford.Basic
public import LogRank.GroupEntropy.Images

/-!
# Scalar subgroups of class-two irreducibles

The radical is the subgroup mapping into the center of the image.
For an irreducible of degree d it has index exactly d². This follows
from character orthogonality, without a choice of matrix representatives.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open GroupEntropy Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G ι A : Type} [Group G] [Fintype ι] [DecidableEq ι]

def radical (U : URep G ι) : Subgroup G :=
  (centralizer (Set.range U.mat.toHomUnits)).comap U.mat.toHomUnits

lemma mem_radical (U : URep G ι) (z : G) :
    z ∈ radical U ↔ ∀ x : G, ⁅x,z⁆ ∈ U.ker := by
  rw [radical, mem_comap, mem_centralizer_iff]
  simp only [URep.ker, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm, Set.forall_mem_range]

lemma inter_radical (U : URep G ι) {z : G} (hz : z ∈ radical U) :
    U.mat z ∈ U.inter U := by
  rw [URep.mem_inter_iff]
  intro x
  have h := (mem_radical U z).mp hz x
  rw [URep.ker, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
  exact congrArg Units.val h

lemma character_scalar (U : URep G ι) {z : G} {c : ℂ} (hc : U.mat z = c • 1) (x : G) :
    U.chi (z * x) = c * U.chi x := by
  rw [URep.chi, map_mul, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  rfl

variable [Fintype G] [Fintype A] (P : Table G A) (a : A)

lemma support_radical (hc : ClassTwo G) {z : G} (hz : P.chi a z ≠ 0) :
    z ∈ radical (P.rep a) := by
  rw [mem_radical]
  intro x
  obtain ⟨c, he⟩ := P.schur a ((P.rep a).mat ⁅x,z⁆) (fun y => by
    rw [← map_mul, ← map_mul, mem_center_iff.mp (hc x z) y])
  have h := character_scalar _ he z
  rw [commutatorElement_def, inv_mul_cancel_right, URep.chi_conj] at h
  have h₁ : c = 1 := mul_right_cancel₀ hz (h.symm.trans (one_mul _).symm)
  rw [URep.mem_ker, he, h₁, one_smul]

lemma radical_square (hc : ClassTwo G) (z : G) :
    P.chi a z * conj (P.chi a z) =
      if z ∈ radical (P.rep a) then (P.dim a : ℂ)^2 else 0 := by
  by_cases hz : z ∈ radical (P.rep a)
  · rw [ite_eq_left hz]
    obtain ⟨c, he⟩ := P.schur a _ (inter_radical _ hz)
    have h₁ := character_scalar _ he 1
    have h₂ := character_scalar _ he z⁻¹
    rw [mul_one, URep.chi_one, Fintype.card_fin] at h₁
    rw [mul_inv_cancel, URep.chi_one, Fintype.card_fin] at h₂
    rw [Table.chi, ← URep.chi_inv, h₁, mul_comm c, mul_assoc, ← h₂, sq]
  have he : P.chi a z = 0 := by_contra fun h => hz (support_radical P a hc h)
  rw [he, zero_mul, ite_eq_right hz]

theorem radical_index (hc : ClassTwo G) : (radical (P.rep a)).index = (P.dim a)^2 := by
  let D := radical (P.rep a)
  have hs : (Nat.card G : ℂ) = (P.dim a : ℂ)^2 * Nat.card D := by
    calc
      _ = ∑ z, P.chi a z * conj (P.chi a z) := by
        rw [Nat.card_eq_fintype_card]
        simpa using (P.orth a a).symm
      _ = ∑ z ∈ univ.filter (fun z => z ∈ D), (P.dim a : ℂ)^2 := by
        rw [sum_filter]
        exact sum_congr rfl fun z _ => radical_square P a hc z
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
        congr 2
        exact (Fintype.card_subtype (fun z => z ∈ D)).symm
  have hn : Nat.card G = P.dim a ^ 2 * Nat.card D := by exact_mod_cast hs
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := D)) (D.index_mul_card.trans hn)

lemma separating (U : URep G ι) (hu : Function.Injective U.mat) {x : G} (hx : x ≠ 1) :
    ∃ a ∈ Clifford.occurs P U, x ∉ (P.rep a).ker := by
  by_contra! h
  apply hx
  apply hu
  rw [map_one, ← U.chi_id_iff, P.decompose U, Table.combine]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < P.multiplicity U i
  · have hi' := h i ((Clifford.mem_occurs _ _ _).mpr hi)
    rw [Table.chi, ((P.rep i).chi_id_iff x).mpr (((P.rep i).mem_ker x).mp hi')]
  simp [Nat.eq_zero_of_not_pos hi]

end LogRank.Interaction.Solvable
