module
public import LogRank.ClassicalDegree.FormsSpec
public import Mathlib.LinearAlgebra.Determinant

/-!
# Isometry groups under a change of coordinates
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Matrix
open scoped Classical Matrix

variable {F m n : Type} [Field F] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def transferSL (e : (m → F) ≃ₗ[F] (n → F)) (A : SpecialLinearGroup m F) :
    SpecialLinearGroup n F :=
  ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ Matrix.toLin' A.val ∘ₗ e.symm.toLinearMap),
    by rw [LinearMap.det_toMatrix',LinearMap.det_conj,LinearMap.det_toLin',A.property]⟩

lemma transferSL_apply (e : (m → F) ≃ₗ[F] (n → F)) (A : SpecialLinearGroup m F) (v : n → F) :
    transferSL e A • v = e (A • e.symm v) := by
  change LinearMap.toMatrix' _ *ᵥ v = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

lemma sl_ext {A B : SpecialLinearGroup m F} (h : ∀ v : m → F, A • v = B • v) : A = B :=
  Subtype.ext (ext_of_mulVec_single fun _ => h _)

def transferEquiv (e : (m → F) ≃ₗ[F] (n → F)) :
    SpecialLinearGroup m F ≃* SpecialLinearGroup n F where
  toFun := transferSL e
  invFun := transferSL e.symm
  left_inv A := by
    apply sl_ext
    intro v
    simp only [transferSL_apply,LinearEquiv.symm_symm,LinearEquiv.symm_apply_apply]
  right_inv A := by
    apply sl_ext
    intro v
    simp only [transferSL_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]
  map_mul' A B := by
    apply sl_ext
    intro v
    simp only [mul_smul,transferSL_apply,LinearEquiv.symm_apply_apply]

variable {P : (m → F) → (m → F) → F} {Q : (n → F) → (n → F) → F}

def preservingEquiv (e : (m → F) ≃ₗ[F] (n → F)) (he : ∀ x y, Q (e x) (e y) = P x y) :
    preserving P ≃* preserving Q where
  toEquiv := (transferEquiv e).toEquiv.subtypeEquiv fun A => by
    change (∀ x y, P (A • x) (A • y) = P x y) ↔
      ∀ x y, Q (transferSL e A • x) (transferSL e A • y) = Q x y
    constructor
    · intro h x y
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      simp only [transferSL_apply,LinearEquiv.symm_apply_apply,he,h]
    intro h x y
    simpa only [transferSL_apply,LinearEquiv.symm_apply_apply,he] using h (e x) (e y)
  map_mul' A B := Subtype.ext (map_mul (transferEquiv e) A.val B.val)

end LogRank.ClassicalDegree
