module

public import LogRank.TangentAlgebra.Approximation
public import LogRank.ScaleModel.MeanPower

/-!
# Nonnegative exchange pairings for a labelled tensor square
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I V Y : Type} [Fintype V]

lemma sampled_column (T : Matrix I V ℝ) [Fintype Y] {μ : Law Y} (s : Y → V → ℝ) (y : Y) :
    (T * (sample μ s)ᵀ).col y = √(μ y) • (T *ᵥ s y) := by
  rw [col_mul]
  have h : (sample μ s)ᵀ.col y = √(μ y) • s y := rfl
  rw [h,mulVec_smul]

variable [Fintype Y] [Fintype I]

omit [Fintype I] in
lemma lifted_column (T : Matrix I V ℝ) (μ : Law Y) (s : Y → V → ℝ) (y : Y) :
    (liftPair T (doubleSample μ s)).col y =
      √(μ y) • prodVec (T *ᵥ s y) (T *ᵥ s y) := by
  rw [liftPair,doubleSample,sampled_column,kron_prodVec]

lemma transformed_energy [DecidableEq V] (T : Matrix I V ℝ) (μ : Law Y) (s : Y → V → ℝ) :
    fnorm (T * thetaRoot μ s)^2 = μ.E (fun y => vnorm (T *ᵥ s y)^2) := by
  have h : hs2 (T * thetaRoot μ s) = hs2 (T * (sample μ s)ᵀ) := by
    rw [hs2_trace,hs2_trace,transpose_mul,transpose_mul T (sample μ s)ᵀ,
      transpose_transpose,Matrix.mul_assoc,Matrix.mul_assoc T (sample μ s)ᵀ,
      ← Matrix.mul_assoc (thetaRoot μ s),← Matrix.mul_assoc (sample μ s)ᵀ,sample_gram,
      thetaRoot_transpose,thetaRoot,root_mul]
  rw [fnorm_sq,h,hs2_cols]
  simp only [sampled_column,dot_scale,sq_sqrt (μ.nn _),Law.E,vnorm_sq]

/-- The identity permutation contributes the fourth moment, which
dominates the square of the second moment by convexity. -/
lemma sample_lower [DecidableEq V] (T : Matrix I V ℝ) (μ : Law Y) (s : Y → V → ℝ) :
    fnorm (T * thetaRoot μ s)^4 ≤ ip (liftPair T (doubleSample μ s))
      (liftPair T (doubleSample μ s)) := by
  rw [show 4 = 2*2 by rfl,pow_mul,transformed_energy,ip_self,hs2_cols]
  apply le_trans (ScaleModel.E_square μ _)
  simp only [Law.E,lifted_column,dot_scale,sq_sqrt (μ.nn _)]
  simp only [← vnorm_sq,vnorm_prod,sq]
  exact le_rfl

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]

lemma pure_exchange (S : Finset A) (v : (A → W) → ℝ) :
    0 ≤ (prodVec v v) ⬝ᵥ ((prodVec v v) ∘ shuffle W (exchange S)) := by
  let R : Matrix (Words W S) (Words W Sᶜ) ℝ :=
    Matrix.of fun i j => v ((cutWords W S).symm (i,j))
  have hn := psd_pair (cogram_psd R) (cogram_psd R)
  rw [trace_square_sum] at hn
  refine hn.trans_eq ?_
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (((cutWords W S).prodCongr (cutWords W S)).trans
    (Equiv.prodProdProdComm _ _ _ _)) _ _ fun ⟨x,y⟩ => ?_
  have hh (x : A → W) : v x = R (cutWords W S x).1 (cutWords W S x).2 := by
    simp [R]
  simp only [prodVec,Function.comp_apply,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,
    Equiv.prodProdProdComm_apply]
  rw [mul_comm,hh,hh,hh x,hh y,exchange_cut_left,exchange_cut_right]

theorem sample_exchange (T : Matrix (A → W) V ℝ) (μ : Law Y) (s : Y → V → ℝ)
    (S : Finset A) :
    0 ≤ ip (liftPair T (doubleSample μ s))
      (rotate (shuffle W (exchange S)) (liftPair T (doubleSample μ s))) := by
  rw [ip_sum,sum_comm]
  refine sum_nonneg fun y _ => ?_
  let B := liftPair T (doubleSample μ s)
  let e := shuffle W (exchange S)
  change 0 ≤ B.col y ⬝ᵥ (B.col y ∘ e)
  unfold B
  rw [lifted_column]
  have hm (t : ℝ) (v : (A → W) × (A → W) → ℝ) : (t • v) ∘ e = t • (v ∘ e) := rfl
  rw [hm,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact mul_nonneg (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (pure_exchange S _))

end LogRank.TangentAlgebra

