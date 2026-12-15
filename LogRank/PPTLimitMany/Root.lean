module
public import LogRank.PPTLimitMany.Trace
public import LogRank.PPTPower.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Continuous positive square roots and support inverses, including rank-deficient states. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction

variable {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I]

/-- The absolute value gives a continuous extension away from the positive cone. -/
def root (M : Mat I) := CFC.sqrt (CFC.abs M)

open scoped Matrix.Norms.L2Operator in
lemma continuous_root : Continuous (root : Mat I → Mat I) :=
  ContinuousOn.comp_continuous CFC.continuousOn_sqrt CFC.continuous_abs fun M => CFC.abs_nonneg M

lemma root_adj (M : Mat I) : (root M)ᴴ = root M :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian

lemma root_sq {M : Mat I} (h : M.PosSemidef) : root M * root M = M := by
  rw [root,CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg _),CFC.abs_of_nonneg M h.nonneg]

variable (G : State I)

lemma root_op : root G.A = G.op (fun t => (√t : ℂ)) := by
  let D := diagonal (fun i : I => (√(G.eig i) : ℂ))
  have hd : D.PosSemidef := PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨sqrt_nonneg _,rfl⟩)
  have hp : (G.op (fun t => (√t : ℂ))).PosSemidef :=
    hd.mul_mul_conjTranspose_same G.basisM
  rw [root,CFC.abs_of_nonneg _ G.psd.nonneg,CFC.sqrt_eq_iff _ _ G.psd.nonneg hp.nonneg]
  rw [G.op_mul,← G.spectral]
  unfold State.op
  congr 3
  funext i
  dsimp only
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (G.eig_nonneg i)]

def invRoot := G.op (fun t => (√t : ℂ)⁻¹)

lemma invRoot_adj : (invRoot G)ᴴ = invRoot G := by
  simp only [invRoot,G.op_adj,map_inv₀,Complex.conj_ofReal]

lemma invRoot_comm : invRoot G * root G.A = root G.A * invRoot G := by
  rw [root_op,invRoot,G.op_mul,G.op_mul]
  simp only [mul_comm]

lemma root_invRoot : root G.A * invRoot G * root G.A = root G.A := by
  rw [root_op,invRoot,G.op_mul,G.op_mul]
  simp only [mul_inv_mul_cancel]

end Correction

end LogRank.PPT
