module
public import LogRank.PowersEntropy.DPI.Measurement
public import LogRank.PowersEntropy.DPI.Partial
public import LogRank.PowersEntropy.Tensor.Reindex

/-! Positive contractions under tensor insertions and averaging. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [Fintype X]
  [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
lemma Contractive.reindex {F : Mat ι} (h : Contractive F) (g : κ ≃ ι) :
    Contractive (F.submatrix g g) := by
  refine ⟨h.1.submatrix _,?_⟩
  have hs := h.2.submatrix g
  rwa [submatrix_sub,Pi.sub_apply,Pi.sub_apply,submatrix_one _ g.injective] at hs

def pairVec (v : ι → ℝ) (w : κ → ℝ) (i : ι × κ) := v i.1 * w i.2

omit [DecidableEq ι] [DecidableEq κ] in
lemma pair_dot (v : ι → ℝ) (w : κ → ℝ) :
    pairVec v w ⬝ᵥ pairVec v w = (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simp only [dotProduct,Fintype.sum_prod_type,pairVec,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Contractive.compress {F : Mat ι} (h : Contractive F) (T : Matrix ι κ ℝ)
    (ht : ∀ v, (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ v) : Contractive (Tᵀ * F * T) := by
  have hs : (Tᵀ * F * T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.1.conjTranspose_mul_mul_same T
  refine ⟨hs,Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub hs.isHermitian) ?_⟩
  intro v
  rw [star_trivial]
  change 0 ≤ quad _ v
  rw [quad_sub,quad_one,quad_compress]
  exact sub_nonneg.mpr ((h.le _).trans_eq (ht v))

def appendVec (w : κ → ℝ) : Matrix (ι × κ) ι ℝ :=
  Matrix.of fun z i => if i = z.1 then w z.2 else 0

omit [Fintype κ] [DecidableEq κ] in
lemma appendVec_mul (v : ι → ℝ) (w : κ → ℝ) :
    appendVec w *ᵥ v = pairVec v w := by
  ext ⟨i,j⟩
  simp [appendVec,mulVec,dotProduct,pairVec,mul_comm]

def fixRight (F : Mat (ι × κ)) (w : κ → ℝ) : Mat ι :=
  (appendVec w)ᵀ * F * appendVec w

omit [DecidableEq κ] in
lemma fixRight_quad (F : Mat (ι × κ)) (v : ι → ℝ) (w : κ → ℝ) :
    quad (fixRight F w) v = quad F (pairVec v w) := by
  rw [fixRight,quad_compress,appendVec_mul]

omit [DecidableEq κ] in
lemma fixRight_trace (F : Mat (ι × κ)) (w : κ → ℝ) :
    (fixRight F w).trace = quad (ptr F) w := by
  rw [quad_ptr]
  exact sum_congr rfl fun i _ => (quad_col F (appendVec w) i).symm

lemma Contractive.fixRight {F : Mat (ι × κ)} (h : Contractive F)
    {w : κ → ℝ} (hw : w ⬝ᵥ w = 1) : Contractive (fixRight F w) := by
  apply h.compress
  intro v
  rw [appendVec_mul,pair_dot,hw,mul_one]

def flipMat (F : Mat (ι × κ)) : Mat (κ × ι) :=
  F.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

def fixLeft (F : Mat (ι × κ)) (v : ι → ℝ) : Mat κ := fixRight (flipMat F) v

omit [DecidableEq ι] in
lemma fixLeft_quad (F : Mat (ι × κ)) (v : ι → ℝ) (w : κ → ℝ) :
    quad (fixLeft F v) w = quad F (pairVec v w) := by
  rw [fixLeft,fixRight_quad,flipMat,quad_submatrix]
  congr 1
  funext z
  exact mul_comm _ _

omit [DecidableEq ι] in
lemma fixLeft_trace (F : Mat (ι × κ)) (v : ι → ℝ) :
    (fixLeft F v).trace = quad (ptr (flipMat F)) v := fixRight_trace _ _

lemma Contractive.fixLeft {F : Mat (ι × κ)} (h : Contractive F)
    {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) : Contractive (fixLeft F v) :=
  (h.reindex (Equiv.prodComm _ _)).fixRight hv

def average (μ : Law X) (F : X → Mat ι) : Mat ι := ∑ x, μ x • F x

omit [DecidableEq ι] in
lemma quad_average (μ : Law X) (F : X → Mat ι) (v : ι → ℝ) :
    quad (average μ F) v = μ.E (fun x => quad (F x) v) := by
  simp only [average,quad_sum,quad_smul,Law.E]

omit [Fintype ι] [DecidableEq ι] in
lemma psd_average (μ : Law X) (F : X → Mat ι) (h : ∀ x, 0 < μ x → (F x).PosSemidef) :
    (average μ F).PosSemidef := by
  refine posSemidef_sum _ fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_smul]
    exact PosSemidef.zero
  exact (h x hx).smul hx.le

omit [Fintype ι] in
lemma Contractive.of_average {μ : Law X} {F : X → Mat ι} (h : ∀ x, 0 < μ x → Contractive (F x)) :
    Contractive (average μ F) := by
  have he : 1 - average μ F = average μ (fun x => 1 - F x) := by
    simp only [average,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,μ.total,one_smul]
  exact ⟨psd_average _ _ (fun x hx => (h x hx).1),
    he.symm ▸ psd_average _ _ (fun x hx => (h x hx).2)⟩

end LogRank.PowersEntropy
