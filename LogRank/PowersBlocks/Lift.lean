module
public import LogRank.PowersBlocks.Marginal
public import LogRank.PowersBlocks.Bucket
public import LogRank.PowersBlocks.Pinching

/-! Lift a spectral measurement of the second marginal to all registers. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law
namespace Second

def lift (Q : Measurement α κ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Measurement α (ι × κ) where
  F j := embedMat (Q.F j)
  symm j := by rw [← embed_transpose,Q.symm]
  idem j := by rw [← embed_mul,Q.idem]
  orth j k hj := by
    rw [← embed_mul,Q.orth _ _ hj]
    ext u v
    simp [embedMat]
  total := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [Matrix.sum_apply]
    by_cases he : i = j
    · subst j
      simp only [embedMat,of_apply,ite_true,← Matrix.sum_apply,Q.total]
      simp [Matrix.one_apply]
    simp [embedMat,he]

variable (ρ : State (ι × κ)) (Q : Measurement α κ)
lemma mass (j : α) : (lift Q ι).mass ρ j = Q.mass ρ.marginal j := trace_embed _ _

lemma push : (Compression.law ρ (lift Q ι)).push Prod.fst = Q.law ρ.marginal := by
  apply Law.ext
  intro j
  rw [Law.push_apply,Law.E,Fintype.sum_prod_type]
  rw [sum_eq_single j]
  · simp only [ite_true,mul_one,Compression.law_apply]
    exact (Compression.mass ρ (lift Q ι) j).trans (mass ρ Q j)
  · intro k _ hk
    simp [hk]
  simp

omit [DecidableEq κ] in
lemma embed_apply (Y : Mat κ) (i : ι) (x : κ → ℝ) :
    embedMat Y *ᵥ embedVec i x = embedVec i (Y *ᵥ x) := by
  funext u
  obtain ⟨k,j⟩ := u
  by_cases hi : i = k
  · subst k
    simp [mulVec,dotProduct,Fintype.sum_prod_type,embedMat,embedVec,ite_mul,mul_ite]
  simp [mulVec,dotProduct,Fintype.sum_prod_type,embedMat,embedVec,ite_mul,mul_ite,hi,Ne.symm hi]

lemma ptr_quad (j : α) (x : κ → ℝ) :
    quad (ptr (Compression.block ρ (lift Q ι) j)) x =
      quad ρ.marginal.A (Q.F j *ᵥ x) := by
  change _ = quad (ptr ρ.A) _
  rw [quad_ptr,quad_ptr]
  refine sum_congr rfl fun i _ => ?_
  rw [Compression.block_quad]
  exact congrArg (quad ρ.A) (embed_apply (Q.F j) i x)

end Second
end LogRank.PowersBlocks
