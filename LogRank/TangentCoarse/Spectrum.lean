module
public import LogRank.TangentCoarse.Spec
public import LogRank.TangentShift.Main
public import LogRank.TangentQuantum.Rms

/-!
# Exact flattening on a spectral subspace
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ : Law X} {v : X → V → ℝ} {a b t : ℝ}

omit [Fintype U] in
lemma cov_map (μ : Law X) (v : X → V → ℝ) (A : Matrix U V ℝ) :
    second μ (fun x => A *ᵥ v x) = A * second μ v * Aᵀ := by
  simp only [second, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    projector, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

lemma eigenvalues (S : Spectrum μ v) (s : Finset V) :
    (S.basis s)ᵀ * second μ v * S.basis s = diagonal (fun i : s => S.mass i) := by
  rw [Spectrum.basis,transpose_mul,← S.eq,Matrix.mul_assoc _ S.e.Uᵀ (S.e.op S.mass),
    S.e.act_op]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.e.Uᵀ,
    S.e.left,Matrix.one_mul]
  ext i j
  rw [← Matrix.mul_assoc,mul_push_apply,Matrix.mul_diagonal,transpose_apply,diagonal_apply]
  by_cases h : i = j <;> simp [push,h,eq_comm]

/-- All eigenvectors of mass at least b can be scaled to mass exactly b
using a single contraction. -/
lemma flatten_on (S : Spectrum μ v) (s : Finset V) (hb : 0 < b)
    (hs : ∀ i ∈ s, b ≤ S.mass i) :
    ∃ A : Matrix s V ℝ, Op A 1 ∧ second μ (fun x => A *ᵥ v x) = b • (1 : Mat s) := by
  let r (i : s) := √(b / S.mass i)
  have he (i : s) : 0 < S.mass i := hb.trans_le (hs i i.2)
  have hD : Op (diagonal r) 1 := by
    apply Op.of_small
    intro z
    rw [dot_sq,dot_sq]
    apply sum_le_sum
    intro i _
    rw [mulVec_diagonal,mul_pow,show r i ^ 2 = b / S.mass i by
      exact sq_sqrt (div_nonneg hb.le (he _).le)]
    exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (he i)).mpr (hs _ i.2))
  refine ⟨diagonal r * (S.basis s)ᵀ,hD.on_right (S.basis_op s).transpose,?_⟩
  rw [cov_map,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc (diagonal r) _ (second μ v),
    ← Matrix.mul_assoc _ (S.basis s),Matrix.mul_assoc (diagonal r),eigenvalues,diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      mul_right_comm,← sq,show r i ^ 2 = b/S.mass i by exact sq_sqrt (div_nonneg hb.le (he i).le),
      div_mul_cancel₀ _ (he i).ne']
  simp [h]

omit [Fintype V] in
/-- If every rectangle under a nonnegative histogram has area at most t,
the total mass is bounded by a harmonic sum times t. -/
private lemma rectangle_sum {f : V → ℝ} (s : Finset V) (ht : 0 ≤ t)
    (hh : ∀ p ⊆ s, ∀ b, (∀ i ∈ p, b ≤ f i) → (p.card:ℝ)*b ≤ t) :
    ∑ i ∈ s, f i ≤ 2*t*log ((s.card:ℝ)+1) := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨i,hi,hm⟩ := exists_min_image s f he
    have hn : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr he
    have hn' : 0 < (s.card:ℝ) := zero_lt_one.trans_le hn
    have hg := ih _ (erase_ssubset hi) fun p h => hh _ (h.trans (erase_subset _ _))
    rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr he),Nat.cast_one,sub_add_cancel] at hg
    have hf : f i ≤ t/(s.card:ℝ) := (le_div_iff₀ hn').mpr ((mul_comm _ _).trans_le
      (hh _ (Subset.refl _) _ hm))
    have hlog : 1/(2*(s.card:ℝ)) ≤ log ((s.card:ℝ)+1) - log (s.card:ℝ) := by
      have hl := log_le_sub_one_of_pos (div_pos hn' (by positivity : 0 < (s.card:ℝ)+1))
      rw [log_div hn'.ne' (by positivity)] at hl
      have hu := one_div_le_one_div_of_le (by positivity : 0 < (s.card:ℝ)+1)
        (by linarith only [hn] : (s.card:ℝ)+1 ≤ 2*(s.card:ℝ))
      refine hu.trans ?_
      have ha : (s.card:ℝ)/((s.card:ℝ)+1) + 1/((s.card:ℝ)+1) = 1 := by
        rw [← add_div,div_self (by positivity)]
      linarith only [hl,ha]
    have hl := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*t)
    rw [show 2*t*(1/(2*(s.card:ℝ))) = t/(s.card:ℝ) by field_simp] at hl
    rw [← add_sum_erase _ _ hi]
    linarith only [hf,hg,hl]

lemma spectral_rectangle (S : Spectrum μ v) (s : Finset V) (ht : 0 ≤ t)
    (hh : 2*t*log ((s.card:ℝ)+1) < ∑ i ∈ s, S.mass i) :
    ∃ p ⊆ s, ∃ b : ℝ, 0 < b ∧ (∀ i ∈ p, b ≤ S.mass i) ∧ t < (p.card:ℝ)*b := by
  by_contra! h
  refine hh.not_ge (rectangle_sum s ht ?_)
  intro p hp b hb
  rcases le_or_gt b 0 with h₀|h₀
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₀).trans ht
  exact h p hp b h₀ hb

lemma variance_eq (μ : Law X) (v : X → V → ℝ) :
    μ.E (fun x => vnorm (v x - mean μ v)^2) =
      μ.E (fun x => vnorm (v x)^2) - vnorm (mean μ v)^2 := by
  simp only [vnorm_sq,dot_sub_sq,Law.E_sub,Law.E_add,Law.E_const,Law.E_mul_left,← mean_dot]
  ring

lemma small_spectrum_mass (S : Spectrum μ v) (s : Finset V)
    (ha : 0 ≤ a) (hv : Spread μ (fun x => v x - mean μ v) a) :
    μ.E (fun x => vnorm (v x - mean μ v)^2) ≤ a*(Fintype.card s:ℝ) + ∑ i ∈ sᶜ, S.mass i := by
  let f x := S.proj s *ᵥ v x
  have hq : μ.E (fun x => vnorm (f x - mean μ f)^2) ≤ a*(Fintype.card s:ℝ) := by
    have h := hv.rank_bound ha (S.basis_op s).transpose
    rw [one_pow,mul_one] at h
    refine le_trans (μ.E_mono ?_) h
    intro x _
    unfold f
    rw [mean_matrix,← Matrix.mulVec_sub,S.proj_apply]
    exact pow_le_pow_left₀ (vnorm_nn _) (vnorm_small (S.basis_op s).small _) _
  have hm : vnorm (mean μ f)^2 ≤ vnorm (mean μ v)^2 := by
    unfold f
    rw [mean_matrix]
    exact pow_le_pow_left₀ (vnorm_nn _) (vnorm_small (S.proj_op s).small _) _
  have he : μ.E (fun x => vnorm (v x)^2) = ∑ i, S.mass i := by
    simpa only [S.proj_univ,one_mulVec] using S.proj_energy univ
  rw [variance_eq] at hq ⊢
  rw [he,← sum_add_sum_compl s]
  rw [show μ.E (fun x => vnorm (f x)^2) = ∑ i ∈ s, S.mass i from S.proj_energy s] at hq
  linarith only [hm,hq]


/-- A flat image from linear concentration and variance. The high modes
cost only their contribution to the variance, even for nonzero means. -/
theorem input_flatten {B : ℝ} (hb : 0 < B) (ha : 0 ≤ a) (ht : 0 < t)
    (h : Bdd μ v 1) (hv : Spread μ (fun x => v x - mean μ v) a)
    (hvar : a*B + 2*t*log ((Fintype.card V:ℝ)+1) <
      μ.E (fun x => vnorm (v x - mean μ v)^2)) :
    ∃ (U : Type) (_ : Fintype U) (b : ℝ) (A : Matrix U V ℝ),
      0 < b ∧ Op A 1 ∧ second μ (fun x => A *ᵥ v x) = b • (1 : Mat U) ∧
      t < (Fintype.card U:ℝ)*b ∧ (Fintype.card U:ℝ)*b ≤ 1 ∧
      t*B ≤ (Fintype.card U:ℝ) ∧ Fintype.card U ≤ Fintype.card V := by
  let S := Spectrum.make μ v
  let s := univ.filter fun i => B⁻¹ ≤ S.mass i
  have hc := S.card_le s hb (fun i hi => (mem_filter.mp hi).2) h
  have hc' : ((sᶜ : Finset V).card:ℝ) ≤ Fintype.card V :=
    Nat.cast_le.mpr (card_le_univ _)
  have hsum : 2*t*log (((sᶜ : Finset V).card:ℝ)+1) < ∑ i ∈ sᶜ, S.mass i := by
    have hl := log_le_log (by positivity) (add_le_add_left hc' 1)
    linarith only [small_spectrum_mass S s ha hv,hvar,
      mul_le_mul_of_nonneg_left hc ha,mul_le_mul_of_nonneg_left hl ht.le]
  obtain ⟨p,hp,b,hb',hp',ht'⟩ := spectral_rectangle S sᶜ ht.le hsum
  obtain ⟨A,hA,hE⟩ := flatten_on S p hb' hp'
  refine ⟨p,inferInstance,b,A,hb',hA,?_,?_,?_,?_,Fintype.card_le_of_injective _
    Subtype.val_injective⟩
  · rw [hE]
    ext i j
    simp only [Matrix.smul_apply,Matrix.one_apply]
    split_ifs <;> rfl
  · rwa [Fintype.card_coe]
  · rw [Fintype.card_coe]
    exact (S.card_mul _ hp').trans (h.trace_second.trans (by norm_num))
  have hn : p.Nonempty := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left (ht.trans ht') hb'.le))
  obtain ⟨i,hi⟩ := hn
  have hu : b ≤ B⁻¹ := (hp' i hi).trans (le_of_not_ge fun he =>
    mem_compl.mp (hp hi) (mem_filter.mpr ⟨mem_univ _,he⟩))
  rw [Fintype.card_coe,← le_div_iff₀ hb,div_eq_mul_inv]
  exact ht'.le.trans (mul_le_mul_of_nonneg_left hu (by positivity))

end LogRank.TangentCoarse
