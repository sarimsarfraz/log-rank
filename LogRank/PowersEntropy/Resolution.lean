module
public import LogRank.PowersEntropy.Basic

/-! Change of eigenbases for logarithms and finite rank bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A possibly unsorted orthogonal diagonalization. -/
structure Resolution (ρ : State ι) where
  W : Mat ι
  w : ι → ℝ
  left : Wᵀ * W = 1
  right : W * Wᵀ = 1
  decomp : W * diagonal w * Wᵀ = ρ.A

namespace State

variable (ρ : State ι)

def resolution : Resolution ρ := ⟨ρ.U,ρ.eigen,ρ.U_left,ρ.U_right,ρ.spectral⟩

lemma rank_eq : ρ.A.rank = (univ.filter fun i => ρ.eigen i ≠ 0).card := by
  rw [ρ.psd.isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  rfl

lemma H_le_log_rank : ρ.H ≤ log (ρ.A.rank:ℝ) := by
  rw [H_spectrum,rank_eq]
  exact ρ.spectrum.H_le_log_card _ (fun i hi => mem_filter.mpr ⟨mem_univ _,hi.ne'⟩)

lemma rank_pos : 0 < ρ.A.rank := by
  obtain ⟨i,hi⟩ := ρ.spectrum.exists_pos
  rw [rank_eq]
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.ne'⟩⟩

end State

namespace Resolution
variable {ρ : State ι} (D E : Resolution ρ)

lemma act : ρ.A * D.W = D.W * diagonal D.w := by
  rw [← D.decomp,Matrix.mul_assoc,D.left,Matrix.mul_one]

lemma act' : D.Wᵀ * ρ.A = diagonal D.w * D.Wᵀ := by
  rw [← D.decomp,← Matrix.mul_assoc,← Matrix.mul_assoc,D.left,one_mul]

lemma commute :
    diagonal D.w * (D.Wᵀ * E.W) = (D.Wᵀ * E.W) * diagonal E.w := by
  rw [← Matrix.mul_assoc,← D.act',Matrix.mul_assoc,E.act,Matrix.mul_assoc]

lemma commute_fun (f : ℝ → ℝ) :
    diagonal (f ∘ D.w) * (D.Wᵀ * E.W) = (D.Wᵀ * E.W) * diagonal (f ∘ E.w) := by
  ext i j
  have h := congrArg (fun M : Mat ι => M i j) (D.commute E)
  rw [diagonal_mul,mul_diagonal,mul_comm (D.w i)] at h
  rw [diagonal_mul,mul_diagonal,mul_comm (f ∘ D.w <| i)]
  by_cases hz : (D.Wᵀ * E.W) i j = 0
  · rw [hz,zero_mul,zero_mul]
  exact congrArg (fun z => (D.Wᵀ * E.W) i j * f z) (mul_left_cancel₀ hz h)

lemma agrees (f : ℝ → ℝ) :
    D.W * diagonal (f ∘ D.w) * D.Wᵀ = E.W * diagonal (f ∘ E.w) * E.Wᵀ := by
  have h := congrArg (fun T : Mat ι => D.W * T * E.Wᵀ) (D.commute_fun E f)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ E.W,
    E.right,Matrix.mul_one,← Matrix.mul_assoc D.W,← Matrix.mul_assoc D.W,
    D.right,one_mul] at h
  exact h

lemma logM : ρ.logM = D.W * diagonal (log ∘ D.w) * D.Wᵀ :=
  ρ.resolution.agrees D log

lemma trace_test (F : Mat ι) : (F * ρ.A).trace = ∑ i, (D.Wᵀ * F * D.W) i i * D.w i := by
  rw [← D.decomp,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,mul_diagonal]

lemma H_eq : ρ.H = -∑ i, D.w i * log (D.w i) := by
  rw [← neg_inj,← ρ.trace_log_self,D.logM,← D.decomp,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.mul_assoc (D.W * diagonal D.w),D.left,Matrix.mul_one,
    Matrix.mul_assoc D.W,diagonal_mul_diagonal,trace_mul_cycle,D.left,
    one_mul,trace_diagonal,neg_neg]
  rfl

end Resolution
end LogRank.PowersEntropy
