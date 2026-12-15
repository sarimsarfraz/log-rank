module

public import LogRank.ActualLinear.Generation
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-!
# Simplicity of projective special linear groups in dimension at least three
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualLinear
open Matrix.SpecialLinearGroup Subgroup Finset
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

open scoped LinearAlgebra.Projectivization Pointwise
open MulAction

/-- The unipotent radicals of all lines generate SL. Each elementary
root subgroup is already in the radical of its coordinate line. -/
theorem lines_generate [Nontrivial n] :
    (⨆ x : ℙ F (n → F), lineStab x.submodule) = (⊤ : Subgroup (Matrix.SpecialLinearGroup n F)) := by
  apply generate
  intro i j hij a
  let x : ℙ F (n → F) := Projectivization.mk F (Pi.single i 1)
    (Pi.single_ne_zero_iff.mpr one_ne_zero)
  apply le_iSup (fun z : ℙ F (n → F) => lineStab z.submodule) x
  unfold x
  rw [Projectivization.submodule_mk]
  exact SL2Gen.transvection_mem_lineStab hij a

theorem projective_generate [Nontrivial n] :
    iSup (PSL.iwasawaT (F := F) (ι := n)) = ⊤ := by
  let p := QuotientGroup.mk' (center (Matrix.SpecialLinearGroup n F))
  change (⨆ x : ℙ F (n → F), (lineStab x.submodule).map p) = ⊤
  rw [← Subgroup.map_iSup,lines_generate]
  exact map_top_of_surjective p (QuotientGroup.mk'_surjective _)

/-- The point subgroups are the same unipotent radicals as in the
two-dimensional criterion. Generation above works in every dimension. -/
def projective_structure [Nontrivial n] :
    IwasawaStructure (Matrix.ProjectiveSpecialLinearGroup n F) (ℙ F (n → F)) where
  T := PSL.iwasawaT
  is_comm x := by
    have : IsMulCommutative (lineStab x.submodule) := by
      rw [← Projectivization.mk_rep x, Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span x.rep
    exact Subgroup.map_isMulCommutative _ _
  is_conj g x := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    unfold PSL.iwasawaT
    rw [PSL.smul_submodule,lineStab_smul,PSL.iwasawaT_map_conj]
  is_generator := projective_generate

theorem simple_of_perfect [Nontrivial n] [Group.IsPerfect (Matrix.SpecialLinearGroup n F)] :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup n F) := by
  have hp : Group.IsPerfect (Matrix.ProjectiveSpecialLinearGroup n F) := inferInstance
  exact MulAction.IwasawaStructure.isSimpleGroup hp.commutator_eq_top
    projective_structure inferInstance

/-- Simplicity of PSL in matrix size at least three holds for arbitrary
fields, without any assumption on the field cardinality. -/
theorem psl_simple (hn : 3 ≤ Fintype.card n) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup n F) := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have := sl_perfect (F := F) hn
  exact simple_of_perfect

#print axioms psl_simple

end LogRank.ActualLinear
