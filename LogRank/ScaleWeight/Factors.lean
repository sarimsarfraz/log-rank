module
public import LogRank.ScaleWeight.Blocks

/-! Lifting the truncated sample matrix to a short tensor sum in the original spaces. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

structure Factors (W Z V U : Type) where
  Y : Type
  [fin : Fintype Y]
  A : Y → Matrix W V ℝ
  H : Y → Matrix Z U ℝ

attribute [instance] Factors.fin

namespace Factors
variable (d : Factors W Z V U)

def matrix := ∑ i, d.A i ⊗ₖ d.H i

def Cost (R : ℝ) : Prop :=
  (Fintype.card d.Y : ℝ) ≤ R^2 ∧ (∀ i, Op (d.A i) R) ∧ (∀ i, Op (d.H i) R)

lemma op (h : d.Cost R) : Op d.matrix (R^4) := by
  have hh := Op.sum_bound (s := univ) (A := fun i => d.A i ⊗ₖ d.H i)
    (fun i _ => (h.2.1 i).kron (h.2.2 i))
  rw [card_univ,← sq] at hh
  exact hh.mono ((mul_le_mul_of_nonneg_right h.1 (sq_nonneg R)).trans_eq (by ring))

end Factors

lemma flatten_le (h : Op C R) (hv : Bdd μ v 1) (hu : Bdd μ u 1) :
    hs2 (flatten μ C v u) ≤ R^2 := by
  rw [flatten_energy]
  refine μ.E_le_of_forall_le fun x hx => μ.E_le_of_forall_le fun y hy =>
    pow_le_pow_left₀ (vnorm_nn _) ?_ _
  apply (h.apply _).trans
  rw [vnorm_prod]
  exact mul_le_of_le_one_right h.nn ((mul_le_of_le_one_right (vnorm_nn _) (hu y hy)).trans
    (hv x hx))

theorem approximate (hk : 0 < κ) (hk' : κ ≤ 1)
    (h : Op C R) (hv : Bdd μ v 1) (hu : Bdd μ u 1) :
    ∃ d : Factors W Z V U, d.Cost (R/κ) ∧ Op (flatten μ (C-d.matrix) v u) κ := by
  obtain ⟨Y,_,t,s,hc,ht,hs,he⟩ := truncate hk (flatten_le h hv hu)
  let d : Factors W Z V U := ⟨Y,fun i => combine (blocks μ (axes C) u) (t i),
    fun i => combine (blocks μ C v) (s i)⟩
  refine ⟨d,⟨hc,fun i => ?_,fun i => ?_⟩,?_⟩
  · refine (combine_op h.nn (blocks_square (axes_op h) hu) (t i)).mono ?_
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (ht i) h.nn
  · refine (combine_op h.nn (blocks_square h hv) (s i)).mono ?_
    exact (mul_le_of_le_one_right h.nn (hs i)).trans (le_div_iff₀ hk |>.mpr
      (mul_le_of_le_one_right h.nn hk'))
  · rw [flatten_sub,Factors.matrix,flatten_sum]
    change Op (flatten μ C v u - ∑ i : Y, flatten μ
      (combine (blocks μ (axes C) u) (t i) ⊗ₖ combine (blocks μ C v) (s i)) v u) κ
    simp only [flatten_prod,combo_rev,combo]
    exact he

end LogRank.ScaleWeight
