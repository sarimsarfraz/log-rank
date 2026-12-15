module
public import LogRank.PowersBlocks.Trace
public import LogRank.PowersEntropy.Split

/-! Transporting the split test back to the flat tensor index. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}


def move (f : ι ≃ κ) (M : Measurement α ι) : Measurement α κ where
  F a := (M.F a).submatrix f.symm f.symm
  symm a := by rw [transpose_submatrix,M.symm]
  idem a := by rw [← submatrix_mul _ _ _ f.symm _ f.symm.bijective,M.idem]
  orth a b h := by
    rw [← submatrix_mul _ _ _ f.symm _ f.symm.bijective,M.orth _ _ h]
    rfl
  total := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [submatrix_apply,← Matrix.sum_apply,M.total,Matrix.one_apply,f.symm.injective.eq_iff]

lemma undo (f : ι ≃ κ) (M : Measurement α ι) (a : α) :
    ((move f M).F a).submatrix f f = M.F a := by
  ext i j
  simp [move]

lemma move_mass (f : ι ≃ κ) (M : Measurement α ι) (ρ : State κ) :
    (move f M).mass ρ = M.mass (ρ.pull f) := by
  funext a
  rw [Measurement.mass,Measurement.mass,← trace_submatrix f,submatrix_mul _ _ _ f _ f.bijective,
    undo]
  rfl

namespace Second

variable (e : Ensemble X ι)

def jointState (m : ℕ) := (e.ρ (m+1)).pull (peel m ι)

def experiment (m : ℕ) (U : ℝ) := move (peel m ι) (meter (jointState e m) U)

lemma experiment_mass : (experiment e m U).mass (e.ρ (m+1)) =
    (meter (jointState e m) U).mass (jointState e m) := move_mass _ _ _

lemma experiment_mean (hi : e.Isotropic 4) (l : Outcome U) (z : X) (hz : 0 < e.μ z) :
    e.μ.E (fun x => quad ((experiment e m U).F l) (firstVec m (e.s x) (e.s z))) ≤
      reference l := by
  refine first_mean e _ ((experiment e m U).contractive l) hi ?_ z hz
  intro w hw
  rw [peeled,experiment,undo]
  exact trace_budget _ e.card_pos l w hw

end Second
end LogRank.PowersBlocks
