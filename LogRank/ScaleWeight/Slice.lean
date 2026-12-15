module
public import LogRank.ScaleWeight.Factors

/-! The two fixed-vector contractions and their weighted block identities. -/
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

def plug (W : Type) (t : Z → ℝ) : Matrix (W × Z) W ℝ :=
  Matrix.of fun z i => if z.1 = i then t z.2 else 0

omit [Fintype Z] in
lemma plug_act (t : Z → ℝ) (x : W → ℝ) : plug W t *ᵥ x = prodVec x t := by
  ext i
  simp [mulVec_apply,dotProduct,plug,prodVec,mul_comm]

lemma plug_op (W : Type) [Fintype W] (t : Z → ℝ) : Op (plug W t) (vnorm t) :=
  ⟨vnorm_nn _,fun x => by rw [plug_act,vnorm_prod,mul_comm]⟩

lemma plug_tr (t : Z → ℝ) (f : W × Z → ℝ) (i : W) :
    ((plug W t)ᵀ *ᵥ f) i = t ⬝ᵥ (fun j => f (i,j)) := by
  simp [mulVec_apply,dotProduct,plug,Fintype.sum_prod_type]

def contract (C : Matrix (W × Z) (V × U) ℝ) (t : Z → ℝ) :=
  (plug W t)ᵀ * C

def restrict (C : Matrix (W × Z) (V × U) ℝ) (y : U → ℝ) (t : Z → ℝ) :=
  contract C t * plug V y

lemma restrict_op (h : Op C R) {y : U → ℝ} {t : Z → ℝ}
    (hy : vnorm y ≤ 1) (ht : vnorm t ≤ 1) : Op (restrict C y t) R :=
  (((plug_op W t).transpose.mono ht).on_left h).on_right ((plug_op V y).mono hy)

lemma contract_act (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (t : Z → ℝ) (i : W) :
    (restrict C y t *ᵥ x) i = t ⬝ᵥ (fun j => (C *ᵥ prodVec x y) (i,j)) := by
  rw [restrict,contract,← mulVec_mulVec,plug_act,← mulVec_mulVec,plug_tr]

lemma restrict_dot (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (w : W → ℝ) (t : Z → ℝ) :
    prodVec w t ⬝ᵥ (C *ᵥ prodVec x y) = w ⬝ᵥ (restrict C y t *ᵥ x) := by
  rw [restrict,contract,← mulVec_mulVec,plug_act,← mulVec_mulVec,mv_dot (plug W t)ᵀ,transpose_transpose,
    plug_act]

lemma pack_restrict (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (y : U → ℝ) (t : Z → ℝ) :
    block (blocks μ C v) y t = pack μ (fun x => restrict C y t *ᵥ v x) := by
  funext i
  simp only [ScaleSigns.block,pack,contract_act,dotProduct,blocks_eval,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma transposed_entry (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (t : Z → ℝ) (i : X × W) (k : U) :
    ((blocks μ C v i)ᵀ *ᵥ t) k = √(μ i.1) * slice (contract C t) (v i.1) i.2 k := by
  have hg : slice (contract C t) (v i.1) = (plug W t)ᵀ * slice C (v i.1) := by
    rw [contract,slice,slice,Matrix.mul_assoc]
  rw [hg]
  have hh := plug_tr t ((slice C (v i.1)).col k) i.2
  change _ = √(μ i.1) * ((plug W t)ᵀ *ᵥ (slice C (v i.1)).col k) i.2
  rw [hh]
  simp only [blocks,mulVec_apply,dotProduct,Matrix.row_apply,Matrix.col_apply,transpose_apply,
    of_apply,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

end LogRank.ScaleWeight
