module

public import LogRank.AltProjective.Pull

/-!
# Removing the common kernel of the quotient and representation
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

open GroupEntropy
open Real (log)
open scoped Matrix

variable {G A ι : Type} [Group G] [Group A] [Fintype ι] [DecidableEq ι] (π : G →* A)
    (U : URep G ι)

/-- Record the quotient coordinate and the representing matrix together.
The resulting kernel remembers precisely the scalar obstruction. -/
def graph : G →* A × (Matrix ι ι ℂ)ˣ := π.prod U.mat.toHomUnits

def project : (graph π U).range →* A :=
  (MonoidHom.fst A (Matrix ι ι ℂ)ˣ).comp (graph π U).range.subtype

def matrix : (graph π U).range →* Matrix ι ι ℂ :=
  (Units.coeHom _).comp ((MonoidHom.snd A (Matrix ι ι ℂ)ˣ).comp (graph π U).range.subtype)

lemma project_apply (x : G) : project π U ((graph π U).rangeRestrict x) = π x := rfl

lemma matrix_apply (x : G) : matrix π U ((graph π U).rangeRestrict x) = U.mat x := rfl

lemma graph_ext {x y : (graph π U).range} (he : project π U x = project π U y)
    (hm : matrix π U x = matrix π U y) : x = y :=
  Subtype.ext (Prod.ext he (Units.ext hm))

def graphRep : URep (graph π U).range ι where
  mat := matrix π U
  inv g := by
    obtain ⟨x,rfl⟩ := (graph π U).rangeRestrict_surjective g
    rw [← map_inv, matrix_apply, matrix_apply, U.inv]

variable {π U}

lemma graph_scalar (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1)
    (g : (graph π U).range) (hg : project π U g = 1) :
    ∃ z : ℂ, matrix π U g = z • 1 := by
  obtain ⟨x,rfl⟩ := (graph π U).rangeRestrict_surjective g
  exact hk x (MonoidHom.mem_ker.mpr hg)

lemma graph_cover (hπ : Function.Surjective π)
    (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1) : Cover (project π U) := by
  constructor
  · intro a
    obtain ⟨x,hx⟩ := hπ a
    exact ⟨(graph π U).rangeRestrict x,hx⟩
  intro x hx
  have he := MonoidHom.mem_ker.mp hx
  obtain ⟨z,hz⟩ := graph_scalar hk x he
  refine mem_center_iff.mpr fun y => graph_ext _ _ ?_ ?_
  · rw [map_mul,map_mul,he,mul_one,one_mul]
  · rw [map_mul,map_mul,hz,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

lemma graph_detects (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1) :
    Detects (project π U) (graphRep π U) := by
  intro x hx hne
  obtain ⟨z,hz⟩ := graph_scalar hk x hx
  refine ⟨z,fun he => hne (graph_ext _ _ (hx.trans (map_one _).symm) ?_),hz⟩
  rw [hz,he,one_smul,map_one]

end LogRank.AltProjective
