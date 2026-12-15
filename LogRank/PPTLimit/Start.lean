module
public import LogRank.PPTLimit.Smooth
public import LogRank.PPTBlock.Spec

/-!
# A positive label state with its diagonal prescribed and arbitrarily small entropy
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Limit

variable {X : Type} [Fintype X] [DecidableEq X]

def unitLabel (μ : Law X) : Law (X × Unit) where
  mass z := μ z.1
  nn z := μ.nn _
  total := by simp [Fintype.sum_prod_type,μ.total]

def column (μ : Law X) : Matrix (X × Unit) Unit ℂ := of fun x _ => (√(μ x.1):ℂ)

omit [DecidableEq X] in
lemma column_diag (μ : Law X) (x : X × Unit) :
    (column μ * (column μ)ᴴ) x x = (μ x.1:ℂ) := by
  rw [Matrix.mul_apply]
  simp only [column,conjTranspose_apply,of_apply,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (μ.nn _)]
  simp

omit [DecidableEq X] in
lemma column_unit (μ : Law X) : (column μ)ᴴ * column μ = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [column,conjTranspose_apply,of_apply,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (μ.nn _)]
  simp [Fintype.sum_prod_type,← Complex.ofReal_sum,μ.total]

def pureLabel (μ : Law X) : State (X × Unit) where
  A := column μ * (column μ)ᴴ
  psd := posSemidef_self_mul_conjTranspose _
  tr := by rw [trace_mul_comm,column_unit]; simp

lemma pure_entropy (μ : Law X) : (pureLabel μ).H = 0 := by
  let V : State Unit := ⟨1,PosSemidef.one,by simp⟩
  have h : (pureLabel μ).H = V.H := State.gram_entropy rfl (column_unit μ)
  rw [h]
  exact le_antisymm (V.H_le.trans (by simp)) V.H_nn

theorem start (μ : Law X) (hμ : ∀ x, 0 < μ x) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (p : X → Law Unit) (G : State (X × Unit)), Good μ p G ∧ bill μ p G ≤ δ := by
  let U := diagonalState (unitLabel μ)
  have hu : U.A.PosDef := diagonal_pos _ fun z => hμ z.1
  have ht : Tendsto (fun n => (coin n).H + step n*U.H) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero] using coin_zero.add (step_zero.mul_const U.H)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hδ).exists
  let p := fun _ : X => Law.atom ()
  let G := smooth n U (pureLabel μ)
  refine ⟨p,G,⟨hμ,?_,smooth_pos n hu _,?_⟩,?_⟩
  · intro x k
    simp [p,Law.atom]
  · intro x k l
    cases k
    cases l
    have he : U.A (x,()) (x,()) = (μ x:ℂ) := diagonal_apply_eq _ _
    have hf : (pureLabel μ).A (x,()) (x,()) = (μ x:ℂ) := column_diag _ _
    simp only [G,smooth_A,Matrix.add_apply,Matrix.smul_apply,he,hf,
      Complex.real_smul,↓reduceIte,p,Law.atom]
    push_cast
    ring
  · have he : G.H ≤ δ := by
      refine (entropy_upper n U (pureLabel μ)).trans ?_
      rw [pure_entropy,mul_zero,add_zero]
      exact hn.le
    exact (sub_le_self _ (μ.E_nonneg (fun x => (p x).H_nonneg))).trans he

end LogRank.PPT.Block

