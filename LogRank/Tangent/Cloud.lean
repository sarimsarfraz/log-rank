module
public import LogRank.Tangent.Gain

/-! Block entropy increments in the weighted Gram representation. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X]


/-- A real correlation matrix, equivalently the Gram matrix of unit directions. -/
structure Cloud (X : Type) where
  K : Mat X
  psd : K.PosSemidef
  unit : ∀ i, K i i = 1

def weights (p : Law X) : X → ℝ := fun i => √(p i)

lemma weights_sq (p : Law X) (i : X) : (weights p i)^2 = p i :=
  Real.sq_sqrt (p.nn _)

namespace Cloud

variable (D : Cloud X) (p : Law X)

omit [Fintype X] in
lemma symm (i j : X) : D.K j i = D.K i j :=
  congrFun (congrFun (symm_of_psd D.psd) i) j

def Distinct : Prop := ∀ i j, i ≠ j → |D.K i j| < 1

def axis (z : X) := projector (D.K.col z)

def perp (z : X) := D.K - D.axis z

omit [Fintype X] in
lemma rebuild (z : X) : D.axis z + D.perp z = D.K := by rw [perp,add_sub_cancel]

omit [Fintype X] in
lemma axis_psd (z : X) : (D.axis z).PosSemidef := posSemidef_projector _

/-- The density matrix on labels is used at every copy length, including zero. -/
def state (m : ℕ) : State X where
  A := mask (weights p) (pwr D.K m)
  psd := mask_psd _ (pwr_psd D.psd m)
  tr := by
    change ∑ i, mask _ _ i i = 1
    rw [← p.total]
    exact sum_congr rfl fun i _ => by
      rw [mask_apply,pwr_apply,D.unit,one_pow,mul_one,← sq,weights_sq]

def H [DecidableEq X] (m : ℕ) := (D.state p m).H

lemma state_entry (m : ℕ) (i j : X) :
    (D.state p m).A i j = weights p i * D.K i j ^ m * weights p j := rfl

lemma advance (n t : ℕ) :
    pwr D.K t ⊙ (D.state p n).A = (D.state p (n+t)).A := by
  ext i j
  rw [hadamard_apply,pwr_apply,state_entry,state_entry,pow_add]
  ring

def block (z : X) (n t : ℕ) : Mat X :=
  mask (weights p) (pwr (D.axis z) n ⊙ pwr D.K t)

lemma block_average (n t : ℕ) :
    pwr D.K t ⊙ ((D.state p n).A * (D.state p n).A) =
      ∑ z, p z • D.block p z n t := by
  ext i j
  rw [hadamard_apply,Matrix.mul_apply,Finset.mul_sum,Matrix.sum_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [state_entry,state_entry,Matrix.smul_apply,smul_eq_mul,block,mask_apply,hadamard_apply,
    pwr_apply,pwr_apply,axis,projector,vecMulVec_apply,col_apply,col_apply,
    D.symm j z,mul_pow,← weights_sq p z]
  ring

variable [DecidableEq X]

lemma H_zero : D.H p 0 = 0 := by
  have h : (D.state p 0).A.rank ≤ 1 := by
    change (mask (weights p) (pwr D.K 0)).rank ≤ 1
    rw [pwr_zero]
    exact (rank_mask _ _).trans (rank_vecMulVec_le _ _)
  refine le_antisymm ((D.state p 0).H_le_log_rank.trans ?_) (D.state p 0).H_nonneg
  exact log_nonpos (by positivity) (by exact_mod_cast h)

/-- A single upper bound on every anchor controls one block of copies. -/
theorem step {n t : ℕ} {C : ℝ} (hc : 0 < C)
    (h : ∀ z, ov (D.state p (n+t)) (D.block p z n t) ≤ C) :
    D.H p (n+t) - D.H p n ≤ log C := by
  refine schur_gain (D.state p n) (D.state p (n+t)) (pwr_psd D.psd t)
    (fun i => by rw [pwr_apply,D.unit,one_pow]) (D.advance p n t) hc ?_
  rw [D.block_average,ov_sum]
  simp only [ov_scale]
  exact p.E_le_of_forall_le (f := fun z => ov (D.state p (n+t)) (D.block p z n t))
    (fun z _ => h z)

end Cloud
end LogRank.Tangent
