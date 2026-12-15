module

public import LogRank.PowersRegular.LogDet

/-!
# Regularized second moments and linear statistics
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

def moment (a : X → ι → ℝ) (p : X → ℝ) : Mat ι := ∑ x, p x • projector (a x)

def ridge (a : X → ι → ℝ) (p : X → ℝ) (η : ℝ) : Mat ι := η • 1 + moment a p

omit [DecidableEq ι] [Fintype ι] in
lemma moment_psd (a : X → ι → ℝ) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) :
    (moment a p).PosSemidef :=
  posSemidef_sum _ fun _ _ => (posSemidef_projector _).smul (hp _)

omit [Fintype ι] in
lemma ridge_pd (a : X → ι → ℝ) (p : Law X) (hη : 0 < η) : (ridge a p η).PosDef :=
  (PosDef.one.smul hη).add_posSemidef (moment_psd a p.nn)

def score (T : Mat ι) (a : X → ι → ℝ) (F : Mat ι) (x : X) : ℝ :=
  quad F (T *ᵥ a x)

omit [DecidableEq ι] in
lemma score_trace (T : Mat ι) (a : X → ι → ℝ) (F : Mat ι) (p : Law X) :
    p.E (score T a F) = (F * (T * moment a p * Tᵀ)).trace := by
  have he : p.E (score T a F) = (Tᵀ * F * T * moment a p).trace := by
    simp only [Law.E,score,← quad_compress T,quad_trace,moment,Finset.mul_sum,Matrix.mul_smul,
      trace_sum,trace_smul,smul_eq_mul]
  rw [he,Matrix.mul_assoc (Tᵀ * F),Matrix.mul_assoc Tᵀ,trace_mul_comm Tᵀ]
  simp only [Matrix.mul_assoc]

lemma ridge_trace (T : Mat ι) (a : X → ι → ℝ) (F : Mat ι) (p : Law X) (η : ℝ) :
    (F * (T * ridge a p η * Tᵀ)).trace =
      η * (F * (T*Tᵀ)).trace + p.E (score T a F) := by
  rw [score_trace,ridge,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]

def White (T : Mat ι) (a : X → ι → ℝ) (p : Law X) (η : ℝ) : Prop :=
  T * ridge a p η * Tᵀ = 1

lemma White.mean (hT : White T a p η) (F : Mat ι) :
    F.trace = η * (F * (T*Tᵀ)).trace + p.E (score T a F) := by
  rw [← ridge_trace,hT,Matrix.mul_one]

lemma White.iso (hT : White T a p η) (hη : 0 < η) (hF : F.PosSemidef) :
    p.E (score T a F) ≤ F.trace := by
  have hs : (T*Tᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose _
  exact le_trans (le_add_of_nonneg_left (mul_nonneg hη.le (trace_prod_nonneg hF hs)))
    (hT.mean F).symm.le

lemma White.diff (hT : White T a p η) (F : Mat ι) (q : Law X) :
    (F * (T * ridge a q η * Tᵀ)).trace - F.trace =
      q.E (score T a F) - p.E (score T a F) := by
  rw [ridge_trace,hT.mean F]
  ring

lemma White.diff_one (hT : White T a p η) (q : Law X) :
    (T * ridge a q η * Tᵀ).trace - Fintype.card ι =
      q.E (score T a 1) - p.E (score T a 1) := by
  simpa only [Matrix.one_mul,trace_one] using hT.diff 1 q

end LogRank.PowersRegular
