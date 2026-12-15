module

public import LogRank.ScaleAlgebra.Iteration

/-!
# Continuity of the matrix operations in the simultaneous update
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L T : Type} [TopologicalSpace T]

lemma continuous_pull (e : K ≃ I) {X : T → Mat I} (h : Continuous X) :
    Continuous fun t => pull e (X t) := h.matrix_submatrix _ _

lemma continuous_kron {X : T → Mat I} {Y : T → Mat J} (hx : Continuous X)
    (hy : Continuous Y) : Continuous fun t => X t ⊗ₖ Y t :=
  continuous_matrix fun i j => (hx.matrix_elem i.1 j.1).mul (hy.matrix_elem i.2 j.2)

lemma continuous_turn {X : T → Mat (I × J)} (hx : Continuous X) :
    Continuous fun t => turn (X t) := hx.matrix_submatrix _ _

lemma continuous_realign {X : T → Matrix (I × K) (J × L) ℝ} (hx : Continuous X) :
    Continuous fun t => realign (X t) :=
  continuous_matrix fun i j => hx.matrix_elem (i.1,j.1) (i.2,j.2)

lemma continuous_ptr [Fintype I] {X : T → Mat (I × J)} (hx : Continuous X) :
    Continuous fun t => ptr (X t) := continuous_matrix fun i j =>
  continuous_finsetSum _ fun k _ => hx.matrix_elem (k,i) (k,j)

lemma continuous_response [Fintype J] {R : T → Mat (I × J)} {Y : T → Mat J}
    (hr : Continuous R) (hy : Continuous Y) : Continuous fun t => response (R t) (Y t) :=
  continuous_matrix fun i j => continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun l _ => (hr.matrix_elem (i,k) (j,l)).mul (hy.matrix_elem k l)

variable [Fintype I] [Fintype J]

lemma continuous_act {P : T → Matrix K I ℝ} {Q : T → Matrix L J ℝ}
    {F : T → Matrix I J ℝ} (hp : Continuous P) (hq : Continuous Q) (hf : Continuous F) :
    Continuous fun t => act (P t) (Q t) (F t) :=
  (hp.matrix_mul hf).matrix_mul hq.matrix_transpose

lemma continuous_ip {X Y : T → Matrix I J ℝ} (hx : Continuous X) (hy : Continuous Y) :
    Continuous fun t => ip (X t) (Y t) := (hx.matrix_transpose.matrix_mul hy).matrix_trace

omit [Fintype I] [Fintype J] in
lemma continuous_density [Fintype K] [Fintype L] {G : T → Matrix (I × K) (J × L) ℝ}
    {P : T → Mat K} {Q : T → Mat L} (hg : Continuous G) (hp : Continuous P)
    (hq : Continuous Q) : Continuous fun t => density (G t) (P t) (Q t) :=
  continuous_act (continuous_realign hg) (continuous_realign hg) (continuous_kron hp hq)

variable [DecidableEq I] {P : T → Mat I}

lemma continuous_pd_inv (hp : Continuous P) (h : ∀ t, (P t).PosDef) :
    Continuous fun t => (P t)⁻¹ := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (hp.matrix_det.inv₀ fun t => (h t).det_pos.ne').smul hp.matrix_adjugate

lemma continuous_step [Nonempty I] {c : ℝ} (hc : 0 < c) (hp : Continuous P)
    (h : ∀ t, (P t).PosSemidef) : Continuous fun t => step c (P t) := by
  have hu : Continuous fun t => offset I c + P t := continuous_const.add hp
  exact ((fnorm_continuous.comp hu).inv₀
    (fun t => (pd_norm_pos (offset_add_pd hc (h t))).ne')).smul hu

variable [DecidableEq J] {Q : T → Mat J}

lemma continuous_witness (hp : Continuous P) (hq : Continuous Q)
    (h : ∀ t, (P t).PosDef) (k : ∀ t, (Q t).PosDef) {F : Matrix I J ℝ} (hf : F ≠ 0) :
    Continuous fun t => witness (P t) (Q t) F := by
  have hg : Continuous fun t => act (P t)⁻¹ (Q t)⁻¹ F :=
    continuous_act (continuous_pd_inv hp h) (continuous_pd_inv hq k) continuous_const
  have hs : Continuous fun t => scale (P t) (Q t) F :=
    (continuous_ip continuous_const hg).sqrt
  exact (hs.inv₀ fun t => (scale_pos (h t) (k t) hf).ne').smul hg

end LogRank.ScaleAlgebra
