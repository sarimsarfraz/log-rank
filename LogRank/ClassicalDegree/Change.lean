module
public import LogRank.ClassicalDegree.FormsSpec
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Changing coordinates in a finite unitary group

If an invertible matrix identifies a form with the standard pairing,
conjugation identifies its determinant-one stabilizer with Mathlib's
special unitary group. The result is independent of the choice of indices.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]



open Matrix

variable [StarRing F]

lemma standard_mem (A : Matrix n n F) :
    A ∈ unitaryGroup n F ↔ ∀ x y, star (A *ᵥ x) ⬝ᵥ A *ᵥ y = star x ⬝ᵥ y := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
  constructor
  · intro h x y
    rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,h,vecMul_one]
  intro h
  ext i j
  have he := h (Pi.single i 1) (Pi.single j 1)
  rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,Pi.star_single,star_one,
    single_vecMul,dotProduct_single,dotProduct_single] at he
  simpa [Matrix.one_apply,Pi.single_apply,eq_comm] using he

def standard_reindex (e : n ≃ t) :
    specialUnitaryGroup n F ≃* specialUnitaryGroup t F where
  toEquiv := (Matrix.reindex e e).subtypeEquiv fun A => by
    rw [mem_specialUnitaryGroup_iff,mem_specialUnitaryGroup_iff,det_reindex_self,
      mem_unitaryGroup_iff',mem_unitaryGroup_iff',star_eq_conjTranspose,
      star_eq_conjTranspose,conjTranspose_reindex]
    have he : (reindex e e Aᴴ) * (reindex e e A) = reindex e e (Aᴴ * A) :=
      submatrix_mul_equiv Aᴴ A e.symm e.symm e.symm
    have ho : reindex e e (1 : Matrix n n F) = 1 := submatrix_one_equiv e.symm
    rw [he,← ho,Equiv.apply_eq_iff_eq]
  map_mul' A B := Subtype.ext (submatrix_mul_equiv A.val B.val _ e.symm _).symm

variable {P : Matrix n n F} (hp : IsUnit P.det) {H : (n → F) → (n → F) → F}
  (he : ∀ x y, star (P *ᵥ x) ⬝ᵥ P *ᵥ y = H x y)

include hp he in
lemma change_iff (A : Matrix n n F) :
    P * A * P⁻¹ ∈ unitaryGroup n F ↔ ∀ x y, H (A *ᵥ x) (A *ᵥ y) = H x y := by
  have hact (x : n → F) : (P*A*P⁻¹) *ᵥ (P *ᵥ x) = P *ᵥ (A *ᵥ x) := by
    rw [mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul P hp,mul_one,mulVec_mulVec]
  rw [standard_mem]
  constructor
  · intro h x y
    simpa only [hact,he] using h (P *ᵥ x) (P *ᵥ y)
  intro h x y
  have hs : Function.Surjective P.mulVec := fun v =>
    ⟨P⁻¹ *ᵥ v,by rw [mulVec_mulVec,mul_nonsing_inv P hp,one_mulVec]⟩
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  rw [hact,hact,he,he,h]

include hp in
omit [StarRing F] in
lemma change_det (A : Matrix n n F) : (P * A * P⁻¹).det = A.det := by
  rw [det_mul,det_mul,mul_comm _ A.det,mul_assoc,← det_mul,mul_nonsing_inv P hp,det_one,mul_one]

def change (hp : IsUnit P.det) (he : ∀ x y, star (P *ᵥ x) ⬝ᵥ P *ᵥ y = H x y) :
    preserving H ≃* specialUnitaryGroup n F where
  toFun A := ⟨P * A.val.val * P⁻¹,mem_specialUnitaryGroup_iff.mpr
    ⟨(change_iff hp he _).mpr A.property,(change_det hp _).trans A.val.property⟩⟩
  invFun B := by
    have hb := mem_specialUnitaryGroup_iff.mp B.property
    have hx : P * (P⁻¹ * B.val * P) * P⁻¹ = B.val := by
      simp only [← Matrix.mul_assoc,mul_nonsing_inv P hp,one_mul]
      rw [Matrix.mul_assoc,mul_nonsing_inv P hp,mul_one]
    refine ⟨⟨P⁻¹ * B.val * P,?_⟩,(change_iff hp he _).mp ?_⟩
    · rw [← change_det hp,hx,hb.2]
    rw [hx]
    exact hb.1
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    change P⁻¹ * (P * A.val.val * P⁻¹) * P = _
    simp only [← Matrix.mul_assoc,nonsing_inv_mul P hp,one_mul]
    rw [Matrix.mul_assoc,nonsing_inv_mul P hp,mul_one]
  right_inv B := by
    apply Subtype.ext
    change P * (P⁻¹ * B.val * P) * P⁻¹ = _
    simp only [← Matrix.mul_assoc,mul_nonsing_inv P hp,one_mul]
    rw [Matrix.mul_assoc,mul_nonsing_inv P hp,mul_one]
  map_mul' A B := by
    apply Subtype.ext
    change P * (A.val.val * B.val.val) * P⁻¹ = (P * A.val.val * P⁻¹) * (P * B.val.val * P⁻¹)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P⁻¹ P,nonsing_inv_mul P hp,one_mul]

end LogRank.ClassicalDegree
