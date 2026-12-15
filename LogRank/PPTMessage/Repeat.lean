module
public import LogRank.PPTMessage.Operations

/-! Repeating a test on two pairs grouped by sender. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def regroup (I J K L : Type) : ((I × K) × (J × L)) ≃ ((I × J) × (K × L)) :=
  ⟨fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),
   fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun _ => rfl,fun _ => rfl⟩

def paired (T : Mat (I × J)) (R : Mat (K × L)) : Mat ((I × K) × (J × L)) :=
  (T ⊗ₖ R).submatrix (regroup I J K L) (regroup I J K L)

lemma Test.paired_test {T : Mat (I × J)} {R : Mat (K × L)} (ht : Test T) (hr : Test R) :
    Test (paired T R) :=
  ⟨(herm_kron ht.1 hr.1).submatrix _,(ht.2.1.kron hr.2.1).submatrix _,
    (ht.2.2.kron hr.2.2).submatrix (regroup I J K L)⟩

lemma paired_state (ρ : State I) (σ : State J) (ω : State K) (τ : State L) :
    (ρ.tensor ω).A ⊗ₖ (σ.tensor τ).A = paired (ρ.A ⊗ₖ σ.A) (ω.A ⊗ₖ τ.A) := by
  ext i j
  exact mul_mul_mul_comm _ _ _ _

lemma paired_trace (T A : Mat (I × J)) (R B : Mat (K × L)) :
    (paired T R * paired A B).trace = (T*A).trace * (R*B).trace := by
  rw [paired,paired,submatrix_mul_equiv,trace_reorder,← mul_kronecker_mul,trace_kronecker]

lemma score_paired {T : Mat (I × J)} {R : Mat (K × L)} (ht : Test T) (hr : Test R)
    (ρ : State I) (σ : State J) (ω : State K) (τ : State L) :
    score (paired T R) (ρ.tensor ω) (σ.tensor τ) = score T ρ σ * score R ω τ := by
  rw [score,paired_state,paired_trace,← ht.trace_real,← hr.trace_real,← Complex.ofReal_mul,
    Complex.ofReal_re]

end LogRank.PPT
