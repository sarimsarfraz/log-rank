module
public import LogRank.TangentQuantum.Rms
public import LogRank.CubePower.Variance

/-! An averaged single-slot insertion, paired with one additional program register. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {m : ℕ}

def insertMean (m : ℕ) (v : P → ℝ) (a : Z × P → ℝ) : Z × (Fin m → P) → ℝ :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, insertAt i v a

lemma insert_with_extra (i : Fin m) (v w : P → ℝ) (f : Z → ℝ) (a : Z × P → ℝ) :
    (prodVec f (copiesVec (Fin m) v) ⬝ᵥ insertAt i w a) * (v ⬝ᵥ w) =
      (copiesVec (Fin m) v ⬝ᵥ copiesVec (Fin m) w) * (prodVec f v ⬝ᵥ a) := by
  change (pairVec f (copiesVec (Fin m) v) ⬝ᵥ insertAt i w a) * _ = _
  rw [← insertAt_simple i v f,insertAt,insertAt]
  have he (R T : ({j : Fin m // j ≠ i} → P) × (Z × P) → ℝ) :
      (R ∘ separate i) ⬝ᵥ (T ∘ separate i) = R ⬝ᵥ T :=
    (separate i).sum_comp (fun z => R z * T z)
  rw [he,pair_dot_full,copiesVec,copiesVec,copiesVec,copiesVec,productVec_dot,productVec_dot]
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun _ : Fin m => v ⬝ᵥ w) i]
  change _ * (prodVec f v ⬝ᵥ a) * _ = _
  ring

lemma insertMean_dot (hm : 1 ≤ m) (v w : P → ℝ) (f : Z → ℝ) (a : Z × P → ℝ) :
    prodVec (prodVec f (copiesVec (Fin m) v)) v ⬝ᵥ prodVec (insertMean m w a) w =
      (copiesVec (Fin m) v ⬝ᵥ copiesVec (Fin m) w) * (prodVec f v ⬝ᵥ a) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [prod_dot,insertMean,dotProduct_smul,smul_eq_mul,dotProduct_sum,mul_assoc,Finset.sum_mul]
  simp only [insert_with_extra,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ hm'.ne']

lemma insertMean_norm (hm : 1 ≤ m) {v : P → ℝ} (hv : v ⬝ᵥ v = 1) {a : Z × P → ℝ}
    (ha : ∀ z, (fun i => a (z,i)) ⬝ᵥ v = 0) :
    vnorm (insertMean m v a) = vnorm a / √(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs (i : Fin m) : (∑ j : Fin m, insertAt i v a ⬝ᵥ insertAt j v a) = a ⬝ᵥ a := by
    rw [sum_eq_single i (fun j _ hj => insertAt_orth _ _ hj.symm _ _ _ ha)
      (by simp),insertAt_dot i hv]
  apply (sq_eq_sq₀ (vnorm_nn _) (div_nonneg (vnorm_nn _) (Real.sqrt_nonneg _))).mp
  rw [vnorm_sq,insertMean,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    sum_dotProduct,div_pow,vnorm_sq,Real.sq_sqrt hm'.le]
  simp only [dotProduct_sum,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end LogRank.TangentQuantum
