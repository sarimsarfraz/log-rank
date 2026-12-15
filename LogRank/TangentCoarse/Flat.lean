module
public import LogRank.TangentCoarse.Spectrum

/-!
# Trace control of nearly uniform second moments
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν : Law X} {u v : X → V → ℝ} {a b t t' : ℝ}

def uniformGram (V : Type) [Fintype V] : Mat V :=
  (Fintype.card V : ℝ)⁻¹ • (1 : Mat V)

def Flat (μ : Law X) (u : X → V → ℝ) (t : ℝ) : Prop :=
  nuclear (second μ u - uniformGram V) ≤ t

lemma trace_second_norm (μ : Law X) (v : X → V → ℝ) :
    (second μ v).trace = μ.E (fun x => vnorm (v x)^2) := by
  simp only [← moment_self,moment_trace,vnorm_sq]

omit [Fintype V] in
lemma cov_scale (μ : Law X) (v : X → V → ℝ) (c : ℝ) :
    second μ (fun x => c • v x) = c^2 • second μ v := by
  ext i j
  simp only [second, projector, vecMulVec_apply, Pi.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma cov_dist (hu : Bdd μ u a) (hv : Bdd μ v b) (he : Bdd μ (u-v) t) :
    nuclear (second μ u - second μ v) ≤ t*(a+b) := by
  have hd : second μ u - second μ v = moment μ (u-v) u + moment μ v (u-v) := by
    ext i j
    simp only [second,projector,moment,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Pi.sub_apply,
      ← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hd,mul_add,mul_comm t b]
  exact (ScaleNuclear.triangle _ _).trans (add_le_add (he.nuclear hu) (hv.nuclear he))

lemma Flat.transfer (h : Flat μ u a) (he : nuclear (second ν v - second μ u) ≤ b) :
    Flat ν v (b+a) := by
  have hd := ScaleNuclear.triangle (second ν v - second μ u) (second μ u - uniformGram V)
  rw [sub_add_sub_cancel] at hd
  exact hd.trans (add_le_add he h)

lemma Flat.mono (h : Flat μ u a) (he : a ≤ b) : Flat μ u b :=
  le_trans (show nuclear (second μ u - uniformGram V) ≤ a from h) he

lemma Flat.test (h : Flat μ u a) {A : Matrix U V ℝ} (hA : Op A 1) :
    |μ.E (fun x => vnorm (A *ᵥ u x)^2) - (Fintype.card V:ℝ)⁻¹ * hs2 A| ≤ a := by
  have ht := (dual (second μ u - uniformGram V) (hA.transpose.on_left hA).small).trans h
  rw [ip_flip,transpose_mul,transpose_transpose,Matrix.sub_mul,trace_sub,trace_mul_comm,
    uniformGram,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,← hs2_tr,
    ← trace_second] at ht
  simpa only [vnorm_sq,← quad_gram] using ht

lemma Flat.mass (h : Flat μ u a) (S : Spectrum μ u) (s : Finset V) :
    |(∑ i ∈ s, S.mass i) - (s.card:ℝ) * (Fintype.card V:ℝ)⁻¹| ≤ a := by
  have ht := (dual (second μ u - uniformGram V) (S.proj_op s).small).trans h
  rw [ip_flip,S.proj_symm,Matrix.sub_mul,trace_sub,
    uniformGram,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,← S.eq,
    S.proj_op_eq,S.e.op_mul,S.e.op_trace,S.e.op_trace] at ht
  simpa [mul_ite,← sum_filter,mul_comm] using ht

lemma Flat.residual (h : Flat μ u (1/16)) (hd : 0 < (Fintype.card V:ℝ)) :
    ∃ (U : Type) (_ : Fintype U) (A : Matrix U V ℝ), Op A 1 ∧
      second μ (fun x => A *ᵥ u x) = (1/(2*Fintype.card V:ℝ)) • (1 : Mat U) ∧
      (3/4:ℝ)*Fintype.card V ≤ (Fintype.card U:ℝ) ∧ Fintype.card U ≤ Fintype.card V := by
  let S := Spectrum.make μ u
  let s := univ.filter fun i => 1/(2*Fintype.card V:ℝ) ≤ S.mass i
  obtain ⟨A,hA,hE⟩ := flatten_on S s (by positivity : 0 < 1/(2*Fintype.card V:ℝ))
    (fun _ hi => (mem_filter.mp hi).2)
  refine ⟨s,inferInstance,A,hA,?_,?_,Fintype.card_le_of_injective _ Subtype.val_injective⟩
  · rw [hE]
    ext i j
    simp only [Matrix.smul_apply,Matrix.one_apply]
    split_ifs <;> rfl
  rw [Fintype.card_coe]
  have hmass := (abs_le.mp (h.mass S sᶜ)).1
  have hsum : ∑ i ∈ sᶜ, S.mass i ≤ ((sᶜ : Finset V).card:ℝ) * (1/(2*Fintype.card V:ℝ)) :=
    (sum_le_sum (fun i hi => le_of_not_ge (fun h => mem_compl.mp hi
      (mem_filter.mpr ⟨mem_univ i,h⟩)) : ∀ i ∈ sᶜ, S.mass i ≤ 1/(2*Fintype.card V:ℝ))).trans_eq
      (by simp)
  have hc : ((sᶜ : Finset V).card:ℝ)+(s.card:ℝ) = Fintype.card V := by
    exact_mod_cast card_compl_add_card s
  field_simp at hmass hsum
  linarith

lemma Flat.trim (h : Flat μ u t) :
    ∃ A : Mat V, Op A 1 ∧
      Spread μ (fun x => A *ᵥ u x) ((3/2)*(Fintype.card V:ℝ)⁻¹) ∧
      μ.E (fun x => vnorm (u x - A *ᵥ u x)^2) ≤ 3*t := by
  let S := Spectrum.make μ u
  let d := (Fintype.card V:ℝ)⁻¹
  let s := univ.filter fun i => (3/2)*d < S.mass i
  refine ⟨S.proj sᶜ,S.proj_op _,S.proj_spread _ (by positivity) ?_,?_⟩
  · exact fun i hi => le_of_not_gt fun he => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,he⟩)
  simp only [S.proj_compl,sub_mulVec,one_mulVec,sub_sub_cancel,S.proj_energy]
  have hm : (s.card:ℝ)*((3/2)*d) ≤ ∑ i ∈ s, S.mass i := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum fun i hi => (mem_filter.mp hi).2.le :
        ∑ _i ∈ s, (3/2)*d ≤ ∑ i ∈ s, S.mass i)
  have ht := (abs_le.mp (h.mass S s)).2
  change (∑ i ∈ s, S.mass i) - (s.card:ℝ)*d ≤ t at ht
  linarith only [hm,ht]

/-- Keep at least 20/21 of the law. This is also used when a sharp upper
bound on every directional second moment is needed after restriction. -/
lemma small_event {g : X → ℝ} (ht : 0 < t) (hg : ∀ x, 0 ≤ g x)
    (he : μ.E g ≤ t/100) :
    ∃ ν, Shift μ ν (log (21/20)) ∧ ∀ x, 0 < ν x → g x ≤ t := by
  apply Shift.on_weight (by norm_num)
  have h := Stretched.prob_markov μ hg (fun x => ¬ g x ≤ t) (t := t)
    (fun _ _ hx => le_of_not_ge hx)
  rw [Stretched.prob_not] at h
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,h,ht]

lemma event_cost : log (21/20) ≤ 1 :=
  (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

end LogRank.TangentCoarse

