module
public import LogRank.ScaleWeight.Truncation

/-! The weighted cut matrix in sample coordinates, with no invertibility assumption. -/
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

/-- Rectangular square root of the second moment, kept in sample coordinates. -/
def pack (μ : Law X) (v : X → V → ℝ) (i : X × V) := √(μ i.1) * v i.1 i.2

lemma norm_pack (μ : Law X) (v : X → V → ℝ) :
    vnorm (pack μ v)^2 = μ.E (fun x => vnorm (v x)^2) := by
  rw [vnorm_sq,← asMat_cost]
  exact ScaleBalance.sample_sq μ v

lemma pack_bdd (hv : Bdd μ v 1) : vnorm (pack μ v) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [norm_pack]
  exact μ.E_le_of_forall_le fun x hx => pow_le_pow_left₀ (vnorm_nn _) (hv x hx) _

def axes (C : Matrix (W × Z) (V × U) ℝ) : Matrix (Z × W) (U × V) ℝ :=
  push (Equiv.prodComm W Z) * C * push (Equiv.prodComm U V)

lemma axes_op (h : Op C R) : Op (axes C) R :=
  ((Op.push (Equiv.prodComm W Z).injective).on_left h).on_right
    (Op.push (Equiv.prodComm U V).injective)

lemma axes_eval (C : Matrix (W × Z) (V × U) ℝ) (y : U → ℝ) (x : V → ℝ) (j : Z) (i : W) :
    (axes C *ᵥ prodVec y x) (j,i) = (C *ᵥ prodVec x y) (i,j) := by
  have he : push (Equiv.prodComm U V) *ᵥ prodVec y x = prodVec x y := by
    funext z
    rw [push_apply,prodVec,prodVec,mul_comm]
    rfl
  rw [axes,← mulVec_mulVec,he,← mulVec_mulVec,push_apply]
  rfl

/-- The four slots are regrouped across the cut between the two pairs. -/
def flatten (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) : Matrix (X × W) (X × Z) ℝ :=
  Matrix.of fun i j => √(μ i.1) * √(μ j.1) *
    (C *ᵥ prodVec (v i.1) (u j.1)) (i.2,j.2)

lemma axes_flatten (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) : flatten μ (axes C) u v = (flatten μ C v u)ᵀ := by
  ext i j
  simp only [flatten,of_apply,transpose_apply,axes_eval,mul_comm (√(μ i.1))]

omit [Fintype W] [Fintype Z] in
lemma flatten_sub (μ : Law X) (C D : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) : flatten μ (C-D) v u = flatten μ C v u - flatten μ D v u := by
  ext i j
  simp only [flatten,of_apply,Matrix.sub_apply,sub_mulVec,Pi.sub_apply,mul_sub]

omit [Fintype W] [Fintype Z] in
lemma flatten_sum (μ : Law X) (C : I → Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) : flatten μ (∑ i, C i) v u = ∑ i, flatten μ (C i) v u := by
  ext i j
  simp only [flatten,of_apply,Matrix.sum_apply,sum_mulVec,Finset.sum_apply,Finset.mul_sum]

omit [Fintype W] [Fintype Z] in
lemma flatten_prod (μ : Law X) (A : Matrix W V ℝ) (H : Matrix Z U ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) :
    flatten μ (A ⊗ₖ H) v u =
      vecMulVec (pack μ fun x => A *ᵥ v x) (pack μ fun x => H *ᵥ u x) := by
  ext i j
  simp only [flatten,pack,of_apply,vecMulVec_apply,kron_prodVec,prodVec]
  ring

lemma flatten_energy (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) :
    hs2 (flatten μ C v u) = μ.E fun x => μ.E fun y => vnorm (C *ᵥ prodVec (v x) (u y))^2 := by
  simp only [hs2,flatten,of_apply,vnorm_sq,dot_sq,Fintype.sum_prod_type,
    mul_pow,sq_sqrt (μ.nn _),Law.E,Finset.mul_sum,mul_assoc]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

end LogRank.ScaleWeight
