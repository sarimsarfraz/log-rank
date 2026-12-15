module
public import LogRank.TangentArity.Partial
public import LogRank.TangentArity.Low

/-!
# Cutting on two spectra

First discard a small upper tail on the outputs. The second projection
on the mark and the outputs then has bounded partial trace.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X V I W Y : Type} [Fintype X] [Fintype V] [Fintype I] [Fintype W] [Fintype Y]
  [DecidableEq I] [DecidableEq W] {μ : Law X} {P c b r k D M δ t : ℝ} {a : Signal μ V}
  {T : Matrix ((I × W) × Y) V ℝ} {L m : ℕ}

def Coarse (a : Signal μ V) (T : Matrix ((I × W) × Y) V ℝ) (b δ : ℝ) : Prop :=
  ∀ H : Mat W, Op H 1 →
    μ.E (fun x => vnorm (project ((1:Mat I) ⊗ₖ H) T *ᵥ a.v x)^2) ≤
      b/2 * hs2 H + δ^2/4

def Kept (H : Mat W) : Mat (I × W) := (1:Mat I) ⊗ₖ (1-H)

def Traced (J : Mat (I × W)) (t : ℝ) : Prop :=
  Dom (ptr J) (t • (1:Mat W))

variable (H : High (ptr (front a T)) b)

lemma kept_symm : (Kept (I:=I) H.Q)ᵀ = Kept H.Q := by
  rw [Kept,lift_eq,← embed_transpose,transpose_sub,transpose_one,H.symm]

lemma kept_square : Kept (I:=I) H.Q * Kept H.Q = Kept H.Q := by
  rw [Kept,lift_eq,← embed_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    H.square,sub_self,sub_zero]

lemma kept_op : Op (Kept (I:=I) H.Q) 1 := High.project_op (kept_symm H) (kept_square H)

lemma discard_eq : 1 - Kept (I:=I) H.Q = (1:Mat I) ⊗ₖ H.Q := by
  rw [sub_eq_iff_eq_add',Kept,← kronecker_add,sub_add_cancel,one_kronecker_one]

lemma discard_mean (g : Coarse a T b δ) :
    μ.E (fun x => vnorm (project (1 - Kept (I:=I) H.Q) T *ᵥ a.v x)^2) ≤ δ^2/2 := by
  have hl := H.lower.pair (gram_psd H.Q)
  have hu := g H.Q H.op
  rw [hs2_tr,H.symm,H.square,ptr_energy,H.symm,H.square] at hu
  rw [H.symm,H.square,Matrix.smul_mul,H.square,trace_smul,smul_eq_mul,
    trace_mul_comm _ H.Q] at hl
  rw [discard_eq,ptr_energy,H.symm,H.square]
  linarith

lemma discard_prob (g : Coarse a T b δ) (hc : Scalar μ k 1 a.v)
    (hT : Op T P) (hp : 0 < P) (hd : 0 < δ) :
    μ.prob (fun x => δ < vnorm (project (1-Kept H.Q) T *ᵥ a.v x)) ≤
      2 * exp (-k*((δ^2/2)/P^2)^2) := by
  have hu : Op (1-Kept (I:=I) H.Q) 1 := by
    rw [discard_eq]
    simpa only [one_mul] using (Op.one I).kron H.op
  refine (μ.prob_mono ?_).trans (norm_tail hc (project_op hu hT) hp
    (by positivity : 0 < δ^2/2))
  intro x hx
  exact lt_of_le_of_lt (by linarith only [discard_mean H g] : _ ≤ δ^2)
    (sq_lt_sq' (by linarith only [hx,hd]) hx)

lemma kept_cap : Dom (ptr (front a (project (Kept H.Q) T))) (b • (1:Mat W)) := by
  intro w
  rw [Kept,ptr_project,transpose_sub,transpose_one,H.symm]
  have h := H.upper w
  have he := quad_compress (1-H.Q) (ptr (front a T)) w
  rw [transpose_sub,transpose_one,H.symm] at he
  rwa [he] at h

variable (J : High (front a (project (Kept H.Q) T)) c)

lemma traced (hc : 0 < c) (ht : b ≤ c*t) : Traced J.Q t := by
  have hd := (ptr_dom J.lower).trans (kept_cap H)
  rw [ptr_scale] at hd
  intro w
  have h := hd w
  rw [quad_smul,quad_smul,quad_one] at h
  rw [quad_smul,quad_one]
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right ht (dot_nn _))

lemma high_fix (hc : 0 < c) : J.Q * Kept H.Q = J.Q := by
  apply J.fix hc
  rw [project_front,kept_symm H,Matrix.mul_assoc _ (Kept H.Q),kept_square H]

end LogRank.TangentArity.Cut
