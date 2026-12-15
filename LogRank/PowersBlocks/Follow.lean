module
public import LogRank.PowersBlocks.Bands

/-! A measurement chosen conditionally on an earlier projective
measurement, with the first outcome forgotten. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

structure Follow (Q : Measurement α ι) (β : Type) [Fintype β] where
  M : α → Measurement β ι
  comm : ∀ j a, Q.F j * (M j).F a = (M j).F a * Q.F j

namespace Follow
variable {Q : Measurement α ι} (S : Follow Q β)

def op (a : β) := ∑ j, Q.F j * (S.M j).F a

lemma sandwich (j : α) (a : β) :
    Q.F j * (S.M j).F a * Q.F j = Q.F j * (S.M j).F a := by
  rw [S.comm,Matrix.mul_assoc,Q.idem]

lemma op_mul (a b : β) :
    S.op a * S.op b = ∑ j, Q.F j * ((S.M j).F a * (S.M j).F b) := by
  rw [op,op,Matrix.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,sum_eq_single j]
  · rw [← Matrix.mul_assoc,S.sandwich,Matrix.mul_assoc]
  · intro k _ hk
    rw [S.comm j,← Matrix.mul_assoc,Matrix.mul_assoc _ (Q.F j),Q.orth _ _ hk.symm,
      Matrix.mul_zero,Matrix.zero_mul]
  simp

def result : Measurement β ι where
  F := S.op
  symm a := by
    rw [op,transpose_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [transpose_mul,(S.M j).symm,Q.symm,S.comm]
  idem a := by rw [S.op_mul]; simp only [Measurement.idem,op]
  orth a b h := by
    rw [S.op_mul]
    exact sum_eq_zero fun j _ => by rw [(S.M j).orth _ _ h, Matrix.mul_zero]
  total := by
    unfold op
    rw [sum_comm]
    simp only [← Matrix.mul_sum,Measurement.total,Matrix.mul_one]

lemma mass (ρ : State ι) (a : β) : S.result.mass ρ a =
    ∑ j, ((S.M j).F a * (Q.F j * ρ.A * Q.F j)).trace := by
  change (S.op a * ρ.A).trace = _
  rw [op,Matrix.sum_mul,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc _ _ (Q.F j),← Matrix.mul_assoc _ _ ρ.A,trace_mul_comm _ (Q.F j),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,S.sandwich]

lemma quad_op (x : ι → ℝ) (a : β) : quad (S.result.F a) x =
    ∑ j, quad ((S.M j).F a) (Q.F j *ᵥ x) := by
  change quad (S.op a) x = _
  rw [op,quad_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← quad_compress,Q.symm,S.sandwich]

end Follow

end LogRank.PowersBlocks
