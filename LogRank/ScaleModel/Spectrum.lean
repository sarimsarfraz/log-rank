module
public import LogRank.ScaleModel.Operator

/-! Spectral groups for the uncentered second moment of a finite real field. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {X V W I : Type} [Fintype X] [Fintype V] [Fintype W] [Fintype I]
  {μ : Law X} {f : X → V → ℝ} {a b : ℝ}

/-- A uniform upper bound on the covariance quadratic form. -/
def Spread (μ : Law X) (f : X → V → ℝ) (a : ℝ) : Prop :=
  ∀ v, μ.E (fun x => (f x ⬝ᵥ v)^2) ≤ a * (v ⬝ᵥ v)

lemma spread_iff : Spread μ f a ↔ Dom (second μ f) (a • (1 : Mat V)) := by
  simp only [Spread, Dom, quad_second, quad_smul, quad_one, dotProduct_comm]

lemma Spread.quad (h : Spread μ f a) (v : V → ℝ) :
    PowersEntropy.quad (second μ f) v ≤ a * (v ⬝ᵥ v) := by
  simpa only [quad_smul, quad_one] using spread_iff.mp h v

lemma Spread.mono (h : Spread μ f a) (g : a ≤ b) : Spread μ f b :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right g (dot_nn _))

lemma Spread.map (h : Spread μ f a) {A : Matrix W V ℝ} (ha : 0 ≤ a) (g : Op A b) :
    Spread μ (fun x => A *ᵥ f x) (a*b^2) := by
  intro v
  rw [mul_assoc]
  refine le_trans ?_ ((h (Aᵀ *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left (g.transpose.quad v) ha))
  refine le_of_eq (μ.E_congr fun x hx => ?_)
  rw [mv_dot, transpose_transpose]

lemma Spread.smul (h : Spread μ f a) (b : ℝ) : Spread μ (b • f) (b^2*a) := by
  intro v
  simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, mul_pow, Law.E_mul_left]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (sq_nonneg _)

lemma Bdd.spread (h : Bdd μ f a) : Spread μ f (a^2) := by
  intro v
  refine μ.E_le_of_forall_le fun x hx => (dot_cs _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((vnorm_iff ((vnorm_nn _).trans (h x hx))).mp (h x hx)) (dot_nn _)

lemma Spread.image (h : Spread μ f a) (A : Matrix W V ℝ) :
    μ.E (fun x => vnorm (A *ᵥ f x)^2) ≤ a * hs2 A := by
  simp only [vnorm_sq, ← quad_gram, trace_second, hs2_tr]
  have hc := (spread_iff.mp h).pair (gram_psd A)
  rwa [trace_mul_comm, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at hc

lemma Spread.rank_bound (h : Spread μ f a) {A : Matrix W V ℝ}
    (ha : 0 ≤ a) (g : Op A b) :
    μ.E (fun x => vnorm (A *ᵥ f x)^2) ≤ a * (Fintype.card W * b^2) :=
  (h.image A).trans (mul_le_mul_of_nonneg_left g.hs_bound ha)

/-- A single orthonormal eigenbasis retained across all spectral bins. -/
structure Spectrum (μ : Law X) (f : X → V → ℝ) where
  e : Frame V
  mass : V → ℝ
  nn : ∀ i, 0 ≤ mass i
  eq : e.op mass = second μ f

namespace Spectrum
variable (S : Spectrum μ f) (s : Finset V)

def make (μ : Law X) (f : X → V → ℝ) : Spectrum μ f :=
  let h := second_psd μ f
  ⟨frame h.isHermitian, _, spectral_nn h, spectral _⟩

def basis : Matrix V s ℝ := S.e.U * push ((↑) : s → V)

def proj : Mat V := S.basis s * (S.basis s)ᵀ

lemma orth : (S.basis s)ᵀ * S.basis s = 1 := by
  rw [basis, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S.e.Uᵀ,
    S.e.left, Matrix.one_mul, push_gram Subtype.val_injective]

lemma basis_op : Op (S.basis s) 1 := by
  apply Op.of_small
  intro v
  rw [← quad_gram, S.orth, quad_one]

lemma proj_op : Op (S.proj s) 1 := (S.basis_op s).on_left (S.basis_op s).transpose

lemma proj_op_eq : S.proj s = S.e.op (fun i => if i ∈ s then 1 else 0) := by
  let T := push ((↑) : s → V)
  have he : T*Tᵀ = diagonal (fun i => if i ∈ s then (1:ℝ) else 0) := by
    ext i j
    by_cases hi : i ∈ s
    · let k : s := ⟨i,hi⟩
      rw [Matrix.mul_apply, sum_eq_single k]
      · simp [T,push,k,diagonal_apply,hi,eq_comm]
      · intro l _ hl
        have hn : (l:V) ≠ i := fun h => hl (Subtype.ext h)
        simp [T,push,hn]
      · simp
    · have hn : ∀ l : s, (l:V) ≠ i := fun l h => hi (h ▸ l.property)
      simp [T, Matrix.mul_apply, push, hn, diagonal_apply, hi]
  rw [proj, basis, Frame.op, ← he, transpose_mul]
  simp only [T, Matrix.mul_assoc]


lemma proj_univ : S.proj univ = 1 := by
  simp only [S.proj_op_eq, mem_univ, ite_true, S.e.op_one]

lemma proj_compl : S.proj sᶜ = 1 - S.proj s := by
  rw [S.proj_op_eq, S.proj_op_eq, ← S.e.op_one, S.e.op_sub]
  congr 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

lemma proj_sum (g : V → I) :
    ∑ i, S.proj (univ.filter (fun v => g v = i)) = 1 := by
  simp only [proj_op_eq, mem_filter, mem_univ, true_and]
  conv_rhs => rw [← S.e.op_one]
  simp only [Frame.op, ← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 3
  ext i j
  by_cases he : i = j <;> simp [he]

lemma proj_apply (v : V → ℝ) :
    S.proj s *ᵥ v = S.basis s *ᵥ ((S.basis s)ᵀ *ᵥ v) := (mulVec_mulVec _ _ _).symm

lemma proj_symm : (S.proj s)ᵀ = S.proj s := by
  rw [proj, transpose_mul, transpose_transpose]

lemma proj_square : S.proj s * S.proj s = S.proj s := by
  rw [proj, Matrix.mul_assoc, ← Matrix.mul_assoc (S.basis s)ᵀ, S.orth, Matrix.one_mul]

lemma proj_cov :
    second μ (fun x => S.proj s *ᵥ f x) =
    S.e.op (fun i => if i ∈ s then S.mass i else 0) := by
  have h : second μ (fun x => S.proj s *ᵥ f x) =
      S.proj s * second μ f * (S.proj s)ᵀ := by
    simp only [second, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      projector, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rw [h, S.proj_symm, ← S.eq, S.proj_op_eq, S.e.op_mul, S.e.op_mul]
  congr 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

lemma proj_spread (ha : 0 ≤ a) (h : ∀ i ∈ s, S.mass i ≤ a) :
    Spread μ (fun x => S.proj s *ᵥ f x) a := by
  rw [spread_iff, S.proj_cov, ← S.e.op_one, S.e.op_scale]
  refine S.e.op_dom fun i => ?_
  rw [mul_one]
  split
  · exact h i ‹_›
  · exact ha

lemma mass_sum : ∑ i, S.mass i = (second μ f).trace := by rw [← S.eq, S.e.op_trace]

lemma card_mul (h : ∀ i ∈ s, a ≤ S.mass i) :
    (s.card:ℝ) * a ≤ (second μ f).trace := by
  calc
    _ = ∑ _i ∈ s, a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, S.mass i := sum_le_sum h
    _ ≤ ∑ i, S.mass i := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => S.nn i)
    _ = _ := S.mass_sum

lemma card_le (hb : 0 < b) (h : ∀ i ∈ s, b⁻¹ ≤ S.mass i) (hf : Bdd μ f 1) :
    (Fintype.card s : ℝ) ≤ b := by
  rw [Fintype.card_coe]
  have ht := (S.card_mul s h).trans hf.trace_second
  rwa [← div_eq_mul_inv, div_le_iff₀ hb, one_pow, one_mul] at ht

lemma proj_energy :
    μ.E (fun x => vnorm (S.proj s *ᵥ f x)^2) = ∑ i ∈ s, S.mass i := by
  simp only [vnorm_sq, ← moment_trace, moment_self, S.proj_cov, S.e.op_trace]
  rw [← sum_filter]
  simp


/-- Projecting away the eigenvalues above twice the independent bound
costs at most twice the additive trace error. -/
lemma high_error {Δ : Mat V} (hd : Δ.PosSemidef)
    (ht : Dom (second μ f) (a • (1 : Mat V) + Δ))
    (h : ∀ i ∈ s, 2*a ≤ S.mass i) :
    μ.E (fun x => vnorm (S.proj s *ᵥ f x)^2) ≤ 2*Δ.trace := by
  let q := fun i => quad Δ (S.e.U.col i)
  have hq : ∑ i, q i = Δ.trace := by
    simpa only [Frame.op_one, Matrix.mul_one, one_mul, q]
      using (S.e.trace_op Δ (fun _ => 1)).symm
  rw [proj_energy, ← hq, Finset.mul_sum]
  refine le_trans (b := ∑ i ∈ s, 2 * q i) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ =>
      mul_nonneg (by norm_num) (quad_nonneg hd _)))
  refine sum_le_sum fun i hi => ?_
  have hh := ht (S.e.U.col i)
  rw [← S.eq, S.e.op_basis, quad_plus, quad_smul, quad_one, S.e.col_unit, mul_one] at hh
  unfold q
  linarith only [hh,h i hi]

end Spectrum

lemma spectral_split (μ : Law X) (f : X → V → ℝ) (hf : Bdd μ f 1)
    (hb : 0 < b) :
    ∃ (I : Type) (_ : Fintype I) (A : Matrix V I ℝ),
      (Fintype.card I : ℝ) ≤ b ∧ Op A 1 ∧ Op (1 - A * Aᵀ) 1 ∧
      Spread μ (fun x => (1 - A * Aᵀ) *ᵥ f x) b⁻¹ := by
  let S := Spectrum.make μ f
  let s := univ.filter fun i => b⁻¹ < S.mass i
  refine ⟨s, inferInstance, S.basis s, S.card_le s hb ?_ hf, S.basis_op s, ?_⟩
  · intro i hi
    exact (mem_filter.mp hi).2.le
  · rw [← Spectrum.proj, ← S.proj_compl]
    refine ⟨S.proj_op _, S.proj_spread _ (by positivity) ?_⟩
    exact fun i hi => le_of_not_gt (fun h => mem_compl.mp hi
      (mem_filter.mpr ⟨mem_univ _, h⟩))

lemma spectral_trim (μ : Law X) (f : X → V → ℝ) {Δ : Mat V} (hd : Δ.PosSemidef)
    (ha : 0 ≤ a) (ht : Dom (second μ f) (a • (1 : Mat V) + Δ)) :
    ∃ P : Mat V, Op P 1 ∧ Spread μ (fun x => P *ᵥ f x) (2*a) ∧
      μ.E (fun x => vnorm (f x - P *ᵥ f x)^2) ≤ 2*Δ.trace := by
  let S := Spectrum.make μ f
  let s := univ.filter fun i => 2*a < S.mass i
  refine ⟨S.proj sᶜ, S.proj_op _, S.proj_spread _ (by positivity) ?_, ?_⟩
  · exact fun i hi => le_of_not_gt (fun h => mem_compl.mp hi
      (mem_filter.mpr ⟨mem_univ _, h⟩))
  · simp only [S.proj_compl, sub_mulVec, one_mulVec, sub_sub_cancel]
    exact S.high_error _ hd ht fun i hi => (mem_filter.mp hi).2.le

end LogRank.ScaleModel
