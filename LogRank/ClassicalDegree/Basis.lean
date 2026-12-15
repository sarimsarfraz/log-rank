module
public import LogRank.ClassicalDegree.Norm
public import LogRank.ClassicalDegree.Change

/-!
# A hyperbolic basis for the standard unitary group

Two vectors (1,d) and (1,e) of norm zero form a basis if d ≠ e.
The remaining coordinates keep their standard pairing.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]



open Matrix

def basis (n t : Type) [DecidableEq n] [DecidableEq t] (d e : F) :
    Matrix (Index n t) (Index n t) F :=
  fromBlocks (fromBlocks 1 1 (d • 1) (e • 1)) 0 0 1

lemma basis_apply (d e : F) (x : Index n t → F) :
    basis n t d e *ᵥ x = Sum.elim
      (Sum.elim (left x + right x) (d • left x + e • right x)) (tail x) := by
  rw [basis,fromBlocks_mulVec,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add,
    smul_mulVec,smul_mulVec,one_mulVec,one_mulVec,one_mulVec]
  rfl

variable {d e : F}

lemma basis_unit (hne : e ≠ d) : IsUnit (basis n t d e).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro x y h
  rw [basis_apply,basis_apply] at h
  have he (i : n) : left x i + right x i = left y i + right y i :=
    congrFun h (.inl (.inl i))
  have he' (i : n) : d * left x i + e * right x i = d * left y i + e * right y i :=
    congrFun h (.inl (.inr i))
  funext i
  rcases i with (i|i)|j
  · change left x i = left y i
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination e * he i - he' i
  · change right x i = right y i
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination he' i - d * he i
  exact congrFun h (.inr j)

lemma basis_scalar {σ : F →+* F} (hs : Function.Involutive σ)
    (hd : σ d * d = -1) (he : σ e * e = -1) (x y u v : F) :
    σ (x+y) * (u+v) + σ (d*x+e*y) * (d*u+e*v) =
      (1+σ d*e) * (σ x * v) + σ ((1+σ d*e) * (σ u * y)) := by
  simp only [map_add,map_mul,map_one,hs d,hs u]
  linear_combination σ x * u * hd + σ y * v * he

lemma basis_hermitian {σ : F →+* F} (hs : Function.Involutive σ)
    (hd : σ d * d = -1) (he : σ e * e = -1) (x y : Index n t → F) :
    pair σ (basis n t d e *ᵥ x) (basis n t d e *ᵥ y) =
      hermitian σ (1+σ d*e) (pair σ) x y := by
  rw [basis_apply,basis_apply,hermitian]
  simp only [pair,dotProduct,Fintype.sum_sum_type,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,map_sum,← Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => basis_scalar hs hd he _ _ _ _)

variable [StarRing F] [Finite F]

/-- Explicit identification of the standard pairing on 2n+t coordinates.
Only a nontrivial involution on the finite field is required. -/
theorem hyperbolic (hn : starRingEnd F ≠ RingHom.id F) :
    ∃ c : F, Nonempty (unitary n (starRingEnd F) c (pair (n := t) (starRingEnd F)) ≃*
      Matrix.specialUnitaryGroup (Index n t) F) := by
  have hs : Function.Involutive (starRingEnd F) := star_star
  obtain ⟨d,e,hne,hd,he⟩ := norm_pair hs hn
  exact ⟨1+starRingEnd F d*e,⟨change (basis_unit hne) (basis_hermitian hs hd he)⟩⟩

end LogRank.ClassicalDegree
