module
public import LogRank.TangentArity.Directional
public import LogRank.TangentArity.Low

/-! Uniform directional tests after spectral compression. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X V Z Y E : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype E]
  {μ : Law X} {a : Signal μ V} {c P r q k M D δ : ℝ} {T : Matrix (Z × Y) V ℝ}
  {A : Matrix Y E ℝ} {U : Matrix Z E ℝ} {L m : ℕ}

lemma unit_test (hp : 0 ≤ P) (h : ∀ v, vnorm v ≤ 1 → vnorm (A *ᵥ v) ≤ P) : Op A P := by
  refine ⟨hp,fun u => ?_⟩
  obtain ⟨v,hv,he⟩ := unit_direction u
  conv_lhs => rw [he,mulVec_smul,vnorm_scale,abs_of_nonneg (vnorm_nn _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h v hv) (vnorm_nn _)

def Checked (a : Signal μ V) (T : Matrix (Z × Y) V ℝ) (Q : Mat Z) (q : ℝ) (x : X) : Prop :=
  ∀ z, vnorm z ≤ 1 →
    vnorm ((block T (a.v x))ᵀ *ᵥ (Q *ᵥ z))^2 ≤ quad (front a T) z + 1/q^6

variable [DecidableEq Z]

lemma High.check (h : High (front a T) c) (g : Room k q) (hc : 0 < c)
    (hp : Op T P) (ht : P ≤ q) (hd : P^2 ≤ c*q^25) (hs : Scalar μ k 1 a.v) :
    μ.prob (fun x => ¬ Checked a T h.Q q x) ≤ exp (-(q^80000)) := by
  obtain ⟨I,fI,B,hB,he,hl⟩ := h.budget
  have hi := le_of_mul_le_mul_left (hl.trans ((front_bound hp).trans hd)) hc
  refine (μ.prob_mono ?_).trans (direction_uniform g hi (hp.mono ht) hB hs)
  intro x hx h₁
  apply hx
  intro z hz
  have hz' : vnorm (Bᵀ *ᵥ z) ≤ 1 := by simpa only [one_mul] using hB.transpose.eval hz
  have hu := h₁ _ hz'
  unfold direction at hu
  have heq : B *ᵥ Bᵀ *ᵥ z = h.Q *ᵥ z := by rw [mulVec_mulVec,he]
  simp only [heq,← front_quad] at hu
  have hm := h.contract z
  have hh := quad_compress h.Q (front a T) z
  rw [h.symm] at hh
  rw [hh] at hm
  exact hu.trans (add_le_add hm le_rfl)

omit [DecidableEq Z] in
lemma Checked.op {Q : Mat Z} {x : X} (h : Checked a T Q q x)
    (hf : Flat a T 2) (hq : 1 ≤ q) :
    Op (Qᵀ * block T (a.v x)) 2 := by
  rw [← transpose_transpose (Qᵀ * _)]
  apply Op.transpose
  rw [transpose_mul,transpose_transpose]
  refine unit_test (by norm_num) fun z hz => ?_
  rw [← mulVec_mulVec]
  have he := h z hz
  rw [front_quad] at he
  refine le_of_sq_le_sq (he.trans ?_) (by norm_num)
  have hv := hf z
  have hu := (vnorm_iff zero_le_one).mp hz
  have ht := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n:=6) hq)
  linarith only [hv,hu,ht]

theorem first_limit (h : LowParams V Z k P c r δ M D L m) (g : Room k q)
    (hreg : Regularization L) (hc : 0 < c) (ht : P ≤ q) (hd : P^2 ≤ c*q^25) (he : δ ≤ 1)
    (hs : Scalar μ k 1 a.v) (hp : Op T P) (hr : RowCap T r) (hf : Flat a T 2) :
    μ.prob (fun x => ¬ Op (block T (a.v x)) 3) ≤
      exp (-(q^80000)) + exp (-(k^(1/8:ℝ))) := by
  let J := High.make (front_psd a T) hc.le
  have hh := J.check g hc hp ht hd hs
  have hl := low h hreg hs (project_op J.comp_op hp) (hr.project J.comp_op) J.flat
  refine (μ.prob_mono ?_).trans ((prob_union _ _ _).trans (add_le_add hh hl))
  intro x hx
  refine or_iff_not_imp_left.mpr fun h₀ h₁ => hx ?_
  have hm := (not_not.mp h₀).op hf g.one
  rw [J.symm] at hm
  rw [project_block,Matrix.sub_mul,Matrix.one_mul] at h₁
  have ho := (h₁.add hm).mono (by linarith only [he] : δ+2 ≤ 3)
  rwa [sub_add_cancel] at ho

end LogRank.TangentArity.Cut
