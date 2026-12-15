module

public import LogRank.GroupEntropy.Averager
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Unitary actions on finite-dimensional complex inner product spaces

An invariant subspace has invariant orthogonal complement. Conjugating by
the sum map splits the trace. We also give coordinates in an orthonormal basis.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Module
namespace LogRank.GroupEntropy

structure Action (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  ρ : G →* Module.End ℂ E
  adj : ∀ g x y, ⟪ρ g x, y⟫_ℂ = ⟪x, ρ g⁻¹ y⟫_ℂ

namespace Action
variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : Action G E)

def Stable (V : Submodule ℂ E) : Prop := ∀ g, ∀ x ∈ V, U.ρ g x ∈ V

variable {U} {V : Submodule ℂ E}

lemma Stable.orthogonal (h : U.Stable V) : U.Stable Vᗮ := by
  intro g x hx
  apply (V.mem_orthogonal _).mpr
  intro y hy
  have he := U.adj g⁻¹ y x
  rw [inv_inv] at he
  exact he.symm.trans ((V.mem_orthogonal _).mp hx _ (h g⁻¹ y hy))

def restrict (U : Action G E) {V : Submodule ℂ E} (h : U.Stable V) : Action G V where
  ρ :=
    { toFun := fun g => (U.ρ g).restrict (h g)
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change U.ρ 1 x.val = x.val
        rw [map_one]
        rfl
      map_mul' := by
        intro g t
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change U.ρ (g * t) x.val = U.ρ g (U.ρ t x.val)
        rw [map_mul]
        rfl }
  adj g x y := U.adj g x.val y.val

variable (U) [FiniteDimensional ℂ E]

def char (g : G) : ℂ := LinearMap.trace ℂ E (U.ρ g)

lemma char_split (h : U.Stable V) (g : G) :
    U.char g = (U.restrict h).char g + (U.restrict h.orthogonal).char g := by
  let e := V.prodEquivOfIsCompl Vᗮ V.isCompl_orthogonal
  let F := LinearMap.prodMap ((U.restrict h).ρ g) ((U.restrict h.orthogonal).ρ g)
  have he : U.ρ g = e.conj F := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨v,w⟩, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact map_add (U.ρ g) v.val w.val
  unfold char
  rw [he, LinearMap.trace_conj']
  exact LinearMap.trace_prodMap' _ _

lemma adjoint_eq (g : G) : LinearMap.adjoint (U.ρ g) = U.ρ g⁻¹ := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [LinearMap.adjoint_inner_right, U.adj]

def coords : URep G (Fin (finrank ℂ E)) where
  mat := (LinearMap.toMatrixAlgEquiv (stdOrthonormalBasis ℂ E).toBasis).toMonoidHom.comp U.ρ
  inv g := by
    let b := stdOrthonormalBasis ℂ E
    change LinearMap.toMatrix b.toBasis b.toBasis (U.ρ g⁻¹) = _
    rw [← U.adjoint_eq g, LinearMap.toMatrix_adjoint]
    rfl

lemma char_eq : U.char = U.coords.chi := by
  funext g
  exact LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ E).toBasis (U.ρ g)

end Action
end LogRank.GroupEntropy
