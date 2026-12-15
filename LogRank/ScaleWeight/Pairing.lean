module
public import LogRank.ScaleWeight.Gauge

/-! The independent pairing is a bilinear test of the weighted cut. -/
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

def common (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :=
  μ.E fun x => prodVec (w x) (z x) ⬝ᵥ (C *ᵥ prodVec (v x) (u x))

def apart (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :=
  μ.E fun x => μ.E fun y => prodVec (w x) (z y) ⬝ᵥ (C *ᵥ prodVec (v x) (u y))

lemma apart_eval (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :
    apart μ C v u w z = pack μ w ⬝ᵥ (flatten μ C v u *ᵥ pack μ z) := by
  simp only [apart,Law.E,dotProduct,Fintype.sum_prod_type,prodVec,pack,mulVec_apply,
    Matrix.row_apply,flatten,of_apply,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  calc
    _ = (√(μ x))^2 * ((√(μ y))^2 * (w x i * z y j *
        ∑ k, ∑ l, C (i,j) (k,l) * (v x k * u y l))) := by
      rw [sq_sqrt (μ.nn x),sq_sqrt (μ.nn y)]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

lemma apart_residual {D : Matrix (W × Z) (V × U) ℝ}
    (h : Op (flatten μ (C-D) v u) κ) (hw : Bdd μ w 1) (hz : Bdd μ z 1) :
    |apart μ C v u w z - apart μ D v u w z| ≤ κ := by
  rw [apart_eval,apart_eval,← dotProduct_sub,← sub_mulVec,← flatten_sub]
  refine (dot_bound _ _).trans ((mul_le_of_le_one_left (vnorm_nn _) (pack_bdd hw)).trans ?_)
  simpa using h.eval (pack_bdd hz)

lemma common_sum (μ : Law X) (C : I → Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :
    common μ (∑ i, C i) v u w z = ∑ i, common μ (C i) v u w z := by
  simp only [common,sum_mulVec,dotProduct_sum,Law.E_sum_finset]

lemma apart_sum (μ : Law X) (C : I → Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :
    apart μ (∑ i, C i) v u w z = ∑ i, apart μ (C i) v u w z := by
  simp only [apart,sum_mulVec,dotProduct_sum,Law.E_sum_finset]

end LogRank.ScaleWeight
