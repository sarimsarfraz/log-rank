module

public import LogRank.AltSlots.Columns

/-!
# Orthogonal copies exhaust the isotypic projection
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A ι : Type} [Group G] [Fintype G] [Fintype A] [Fintype ι] [DecidableEq ι]
  {N : Subgroup G} (P : Table N A) (U : URep G ι) (a : A)

open scoped ComplexOrder

lemma complete
    (J : Fin (P.multiplicity (U.restrict N) a) → Matrix ι (Fin (P.dim a)) ℂ)
    (hj : ∀ i, J i ∈ (U.restrict N).inter (P.rep a))
    (ho : ∀ i j, (J i)ᴴ * J j = if i = j then 1 else 0) :
    ∑ i, J i * (J i)ᴴ = projection P U a := by
  let Q := ∑ i, J i * (J i)ᴴ
  have hq : Qᴴ = Q := by
    simp only [Q,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have ht : Q.trace = (projection P U a).trace := by
    have hf (i) : (J i * (J i)ᴴ).trace = (P.dim a:ℂ) := by
      rw [Matrix.trace_mul_comm,ho,ite_eq_left rfl,Matrix.trace_one,Fintype.card_fin]
    simp only [Q,Matrix.trace_sum,hf,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,projection_trace,mul_comm]
  have hQ (i) : Q * J i = J i := by
    unfold Q
    rw [Matrix.sum_mul,sum_eq_single_of_mem i (mem_univ _)]
    · rw [Matrix.mul_assoc,ho,ite_eq_left rfl,Matrix.mul_one]
    intro k _ hk
    rw [Matrix.mul_assoc,ho,ite_eq_right hk,Matrix.mul_zero]
  have hi : Q * Q = Q := by
    conv_lhs => rhs; unfold Q
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc,hQ]
  have hp : projection P U a * Q = Q := by
    unfold Q
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [← Matrix.mul_assoc,projection_inter P U a (hj i),ite_eq_left rfl]
  have hp' := congrArg Matrix.conjTranspose hp
  rw [Matrix.conjTranspose_mul,hq,projection_adjoint] at hp'
  change Q = _
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_sub,hq,projection_adjoint,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,hi,hp,hp',projection_sq,sub_self,zero_sub,Matrix.trace_neg,
    Matrix.trace_sub,ht,sub_self,neg_zero]

theorem copies_nonempty : Nonempty (Copies P U a) := by
  obtain ⟨J,hj,ho⟩ := orthogonal_family P U a
  exact ⟨⟨J,hj,ho,complete P U a J hj ho⟩⟩

/-- A fixed orthogonal family for this type. No irreducibility of the ambient
action is needed. -/
def copies : Copies P U a := Classical.choice (copies_nonempty P U a)

namespace Copies

variable {P U a} (C : Copies P U a)

@[simp] lemma orth_self (i) : (C.J i)ᴴ * C.J i = 1 := by rw [C.orth,ite_eq_left rfl]

lemma intertwines (i) (n : N) : U.mat (n:G) * C.J i = C.J i * (P.rep a).mat n :=
  (URep.mem_inter_iff _ _ _).mp (C.inter i) n

@[simp] lemma project (i) : projection P U a * C.J i = C.J i := by
  rw [projection_inter P U a (C.inter i),ite_eq_left rfl]

lemma sum_all (P : Table N A) (U : URep G ι) (D : ∀ a, Copies P U a) :
    ∑ a ∈ types P U, ∑ i, (D a).J i * ((D a).J i)ᴴ = 1 := by
  simp_rw [Copies.complete]
  exact sum_projection_types P U

end Copies

end LogRank.AltSlots
