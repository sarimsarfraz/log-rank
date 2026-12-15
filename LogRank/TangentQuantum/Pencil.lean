module
public import LogRank.TangentQuantum.Rms
public import LogRank.ScaleModel.Normalize

/-! Pencils tested against a diffuse mark, allowing a trace error in its covariance. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {u : Signal μ U} {A : Matrix (U × Z) E ℝ} {d R ε : ℝ}

def pencil (u : Signal μ U) (A : Matrix (U × Z) E ℝ) (d : ℝ) (z : X) : Matrix Z E ℝ :=
  ScaleModel.slice (√d • tilt A) (u.v z)

omit [Fintype Z] in
lemma pencil_apply (u : Signal μ U) (A : Matrix (U × Z) E ℝ) (d : ℝ) (z : X) (w : E → ℝ) :
    pencil u A d z *ᵥ w = (√d • tilt A) *ᵥ prodVec (u.v z) w := slice_apply _ _ _

lemma pencil_op (hA : Admissible A R) {z : X} (hz : 0 < μ z) :
    Op (pencil u A (Fintype.card U) z) R := by
  simpa only [signal_norm u hz,mul_one,pencil] using hA.2.slice (u.v z)

def columnTest (A : Matrix (U × Z) E ℝ) (d : ℝ) (w : E → ℝ) : Matrix Z U ℝ :=
  Matrix.of fun i j => √d * (A *ᵥ w) (j,i)

omit [Fintype Z] in
lemma column_apply (A : Matrix (U × Z) E ℝ) (d : ℝ) (w : E → ℝ) (v : U → ℝ) :
    columnTest A d w *ᵥ v = (√d • tilt A) *ᵥ prodVec v w := by
  ext i
  simp only [columnTest,Matrix.of_apply,mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,tilt,prodVec,
    Fintype.sum_prod_type, Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma column_op (hA : Admissible A R) (w : E → ℝ) :
    Op (columnTest A (Fintype.card U) w) (R * vnorm w) := by
  refine ⟨mul_nonneg hA.2.nn (vnorm_nn _),fun v => ?_⟩
  rw [column_apply]
  exact (hA.2.apply _).trans_eq (by rw [vnorm_prod]; ring)

lemma column_hs (hd : 0 ≤ d) (A : Matrix (U × Z) E ℝ) (w : E → ℝ) :
    hs2 (columnTest A d w) = d * ((A *ᵥ w) ⬝ᵥ (A *ᵥ w)) := by
  simp only [hs2_cols,col,transpose_apply,columnTest,of_apply,dotProduct,Fintype.sum_prod_type,
    Finset.mul_sum,← sq,mul_pow,Real.sq_sqrt hd]

lemma Dilute.image {f : X → U → ℝ} (hf : Dilute μ f ε) {C : Matrix Z U ℝ} (hC : Op C R) :
    μ.E (fun z => vnorm (C *ᵥ f z)^2) ≤ (2 / (Fintype.card U : ℝ)) * hs2 C + R^2 * ε := by
  obtain ⟨Δ,hΔ,ht,h⟩ := hf
  simp only [vnorm_sq,← quad_gram,trace_second]
  rw [trace_mul_comm]
  have hg : Dom (Cᵀ * C) (R^2 • (1 : Mat U)) := by
    intro v
    rw [quad_gram,quad_smul,quad_one]
    exact hC.quad _
  refine (h.pair (gram_psd _)).trans ?_
  rw [Matrix.add_mul,trace_add,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,← hs2_tr]
  exact add_le_add le_rfl ((trace_mul_comm Δ _).le.trans ((hg.pair hΔ).trans (by
    rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _))))

lemma pencil_mean (hA : Admissible A R) (hu : Dilute μ u.v ε) (he : R^2 * ε ≤ 1)
    (hd : 0 < Fintype.card U) (w : E → ℝ) :
    μ.E (fun z => vnorm ((√(Fintype.card U : ℝ) • tilt A) *ᵥ prodVec (u.v z) w)^2) ≤
      3 * (w ⬝ᵥ w) := by
  simp only [← column_apply]
  have hp : 0 < (Fintype.card U : ℝ) := by exact_mod_cast hd
  refine (hu.image (column_op hA w)).trans ?_
  rw [column_hs hp.le,← mul_assoc,div_mul_cancel₀ _ hp.ne',mul_pow,vnorm_sq]
  have hc := hA.1.small w
  linarith only [hc, mul_le_mul_of_nonneg_right he (dot_nn w)]

end LogRank.TangentQuantum
