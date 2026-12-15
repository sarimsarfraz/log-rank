module
public import LogRank.ScaleModel.Spectrum
public import LogRank.TangentStates.Spec

/-!
# An effect detecting a large singular value

Pass the program through T, swap the external and internal first
outputs, and apply the adjoint. The joint overlap is the squared norm
of the first-output contraction.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {Z Y V : Type} [Fintype Z] [Fintype Y] [Fintype V]
  [DecidableEq Z] {P : ℝ}

def exchange (Z Y : Type) : Equiv.Perm (Z × Z × Y) where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def inspect (T : Matrix (Z × Y) V ℝ) : Mat (Z × V) :=
  ((1 : Mat Z) ⊗ₖ Tᵀ) * push (exchange Z Y) * ((1 : Mat Z) ⊗ₖ T)

lemma inspect_op {T : Matrix (Z × Y) V ℝ} (h : Op T P) :
    Op (inspect T) (P^2) := by
  simpa only [inspect,one_mul,sq] using
    ((((Op.one Z).kron h.transpose).on_right (Op.push (exchange Z Y).injective)).comp
      ((Op.one Z).kron h))

variable (T : Matrix (Z × Y) V ℝ)

def block (v : V → ℝ) := asMat (T *ᵥ v)

def detector (v : V → ℝ) : Matrix (Z × V) Z ℝ :=
  Matrix.of fun ib j => ∑ y, block T v ib.1 y * T (j,y) ib.2

lemma inspect_act (z : Z → ℝ) (v : V → ℝ) :
    inspect T *ᵥ prodVec z v = detector T v *ᵥ z := by
  rw [inspect,← mulVec_mulVec,← mulVec_mulVec,kron_prodVec,Matrix.one_mulVec]
  funext i
  rw [mulVec_apply,dotProduct,Fintype.sum_prod_type,mulVec_apply,dotProduct]
  rw [sum_eq_single i.1]
  · simp only [Matrix.row_apply,kron_entry,Matrix.one_apply_eq,one_mul,
      push_apply,prodVec,transpose_apply,detector,of_apply,block,asMat,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
    change T (j,y) i.2 * (z j * (T *ᵥ v) (i.1,y)) = _
    ring
  · intro j _ h
    simp [h.symm]
  · simp

omit [DecidableEq Z] in
lemma detector_dot (z : Z → ℝ) (v : V → ℝ) :
    prodVec z v ⬝ᵥ (detector T v *ᵥ z) = vnorm ((block T v)ᵀ *ᵥ z)^2 := by
  have hw (i : Z) :
      v ⬝ᵥ (fun b => (detector T v *ᵥ z) (i,b)) =
        (block T v *ᵥ ((block T v)ᵀ *ᵥ z)) i := by
    simp only [dotProduct,mulVec_apply,Matrix.row_apply,detector,of_apply,
      transpose_apply,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [block,asMat,of_apply,of_apply,mulVec_apply T _ (j,y),dotProduct]
    simp only [Matrix.row_apply,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [vnorm_sq,← mv_dot]
  conv_lhs => rw [dotProduct,Fintype.sum_prod_type]
  conv_rhs => rw [dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [← hw i,dotProduct,mul_sum]
  exact sum_congr rfl fun b _ => by rw [prodVec,mul_assoc]

omit [DecidableEq Z] in
lemma detector_op {T : Matrix (Z × Y) V ℝ} (h : Op T P) {v : V → ℝ}
    (hv : vnorm v ≤ 1) : Op (detector T v) (P^2) := by
  refine ⟨sq_nonneg _,fun z => ?_⟩
  rw [← inspect_act]
  refine (inspect_op h).eval ?_
  rw [vnorm_prod]
  exact mul_le_of_le_one_right (vnorm_nn _) hv




def rowMap (y : Y → ℝ) : Matrix Z V ℝ :=
  Matrix.of fun j b => ∑ i, y i * T (j,i) b

def RowCap (r : ℝ) : Prop :=
  ∀ y, hs2 (rowMap T y) ≤ r * (y ⬝ᵥ y)

omit [DecidableEq Z] in
lemma detector_hs (v : V → ℝ) :
    hs2 (detector T v) = ∑ i, hs2 (rowMap T ((block T v) i)) := by
  simp only [hs2,detector,rowMap,of_apply,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_comm

omit [DecidableEq Z] in
lemma RowCap.detector_bound {T : Matrix (Z × Y) V ℝ} {r : ℝ}
    (h : RowCap T r) (hr : 0 ≤ r) (ht : Op T P)
    {v : V → ℝ} (hv : v ⬝ᵥ v = 1) : hs2 (detector T v) ≤ r * P^2 := by
  rw [detector_hs]
  refine (sum_le_sum fun i _ => h ((block T v) i)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hr
  have hs := ht.quad v
  rw [hv,mul_one,← asMat_cost] at hs
  simpa only [block,dot_sq,hs2] using hs

end LogRank.TangentArity.Cut

