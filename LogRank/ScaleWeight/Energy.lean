module
public import LogRank.ScaleWeight.Slice

/-! Both variance proxies and the mean square of every contracted test. -/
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

lemma transposed_energy (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (t : Z → ℝ) :
    ∑ i, vnorm ((blocks μ C v i)ᵀ *ᵥ t)^2 =
      μ.E (fun x => hs2 (slice (contract C t) (v x))) := by
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type,transposed_entry,mul_pow,
    sq_sqrt (μ.nn _),Law.E,hs2,Finset.mul_sum]

lemma transposed_square (h : Op C R) (hσ : 0 ≤ σ) (hv : Spread μ v σ)
    (hw : (Fintype.card W:ℝ)*σ ≤ T^2) :
    SquareSum (fun i => (blocks μ C v i)ᵀ) ((R*T)^2) := by
  intro t
  rw [transposed_energy]
  have hg : Op (contract C t) (vnorm t * R) := (plug_op W t).transpose.comp h
  calc
    _ ≤ σ * ((Fintype.card W:ℝ) * (vnorm t * R)^2) :=
      (hv.slice _).trans (mul_le_mul_of_nonneg_left hg.hs_bound hσ)
    _ = (Fintype.card W:ℝ) * σ * (vnorm t * R)^2 := by ring
    _ ≤ T^2 * (vnorm t * R)^2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := by ring

lemma mean_square (he : Op (flatten μ C v u) 1) (s : X × W → ℝ) (hs : vnorm s ≤ 1) :
    μ.E (fun x => vnorm (combine (blocks μ C v) s *ᵥ u x)^2) ≤ 1 := by
  rw [← norm_pack,combo]
  have hv := he.transpose.eval hs
  simpa only [mul_one,one_pow] using pow_le_pow_left₀ (vnorm_nn _) hv 2

lemma bounded (h : Op C R) (hv : Bdd μ v 1) :
    Bounded (blocks μ C v) R :=
  fun s hs => (combine_op h.nn (blocks_square h hv) s).mono (mul_le_of_le_one_right h.nn hs)

lemma basic_square (h : Op C R) (hv : Bdd μ v 1) (ht : 1 ≤ T) :
    SquareSum (blocks μ C v) ((R*T)^2) :=
  fun y => (blocks_square h hv y).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.nn (le_mul_of_one_le_right h.nn ht) _) (sq_nonneg _))

end LogRank.ScaleWeight
