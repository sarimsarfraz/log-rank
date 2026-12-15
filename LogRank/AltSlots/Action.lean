module

public import LogRank.AltSlots.Fixed

/-!
# The unitary action on the multiplicity space
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A ι : Type} [Group G] [Fintype G] [Fintype A] [Fintype ι] [DecidableEq ι]
  {N : Subgroup G} (P : Table N A) (U : URep G ι) (a : A)

namespace Copies

variable {P U a} (C : Copies P U a) {S : Subgroup G}

/-- The diagonal entry selected here is independent of the choice on the
admissible subgroup. The entire matrix is a scalar by Schur's lemma. -/
def coeff (g : G) :
    Matrix (Fin (P.multiplicity (U.restrict N) a)) (Fin (P.multiplicity (U.restrict N) a)) ℂ :=
  Matrix.of fun i j => ((C.J i)ᴴ * (U.mat g * C.J j)) ⟨0,P.pos a⟩ ⟨0,P.pos a⟩

lemma coeff_one : C.coeff 1 = 1 := by
  ext i j
  simp only [coeff,Matrix.of_apply,map_one, Matrix.one_mul,C.orth,Matrix.one_apply]
  split <;> simp

lemma coeff_inv (g : G) : C.coeff g⁻¹ = (C.coeff g)ᴴ := by
  ext i j
  simp only [coeff,Matrix.of_apply,Matrix.conjTranspose_apply]
  rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,U.inv]

variable [N.Normal]

lemma block (h : Fixed P a S) (s : S) (i j) :
    (C.J i)ᴴ * (U.mat (s:G) * C.J j) = C.coeff s i j • (1 : Matrix _ _ ℂ) := by
  obtain ⟨z,hz⟩ := P.schur a _ (URep.inter_mul (URep.inter_adjoint (C.inter i))
    (h.mul_inter s (C.inter j)))
  rw [coeff,Matrix.of_apply,hz,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

lemma expand (h : Fixed P a S) (s : S) (j) :
    U.mat (s:G) * C.J j = ∑ i, C.coeff s i j • C.J i := by
  have he := projection_inter P U a (h.mul_inter s (C.inter j))
  rw [ite_eq_left rfl,← C.complete,Matrix.sum_mul] at he
  refine he.symm.trans (sum_congr rfl fun i _ => ?_)
  rw [Matrix.mul_assoc,C.block h s,Matrix.mul_smul,Matrix.mul_one]

lemma coeff_mul (h : Fixed P a S) (s t : S) :
    C.coeff ((s:G)*t) = C.coeff s * C.coeff t := by
  ext i j
  rw [Matrix.mul_apply (M := C.coeff s)]
  change ((C.J i)ᴴ * (U.mat ((s:G)*t) * C.J j)) _ _ = _
  rw [map_mul,Matrix.mul_assoc (U.mat _),C.expand h t,Matrix.mul_sum,
    Matrix.mul_sum,Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rfl

def multiplicityRep (h : Fixed P a S) : URep S (Fin (P.multiplicity (U.restrict N) a)) where
  mat :=
    { toFun := fun s => C.coeff (s:G)
      map_one' := C.coeff_one
      map_mul' := C.coeff_mul h }
  inv s := C.coeff_inv s

theorem acts (h : Fixed P a S) : Acts P U a C S (C.multiplicityRep h) := C.expand h

theorem kernel_scalar (h : Fixed P a S) (s : S) (hs : (s:G) ∈ N) :
    ∃ z : ℂ, (C.multiplicityRep h).mat s = z • 1 := by
  obtain ⟨z,hz⟩ := h.scalar_intersection s hs
  have he (j) : U.mat (s:G) * C.J j = z • C.J j := by
    have hh := C.intertwines j ⟨s,hs⟩
    rw [hz,Matrix.mul_smul,Matrix.mul_one] at hh
    exact hh
  refine ⟨z,?_⟩
  change C.coeff s = _
  ext i j
  rw [coeff,Matrix.of_apply,he,Matrix.mul_smul,C.orth,Matrix.smul_apply,Matrix.smul_apply]
  by_cases hij : i = j <;> simp [hij,Matrix.one_apply]

end Copies

end LogRank.AltSlots
