module

public import LogRank.TangentAlgebra.Power
public import LogRank.ScaleAlgebra.Regroup

/-!
# Compatible one-sided weights from a common density
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {A W V : Type} {p : Blocks A} {E S : Finset A}

/-- Symmetry is required on the tensor rows only. -/
def SymmetricRows (F : Matrix (A → W) V ℝ) : Prop :=
  ∀ x v (σ : Equiv.Perm A), F (x ∘ σ) v = F x v

variable [Fintype A] [DecidableEq A] [Fintype W] [Fintype V]

omit [Fintype V] in
lemma SymmetricRows.action {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    {R : Mat (A → W)} (hr : Invariant R) : SymmetricRows (R * F) := by
  intro x v σ
  simp only [Matrix.mul_apply]
  refine Fintype.sum_equiv (permWord W σ).symm _ _ fun y => ?_
  obtain ⟨z,rfl⟩ := (permWord W σ).surjective y
  rw [Equiv.symm_apply_apply,permWord_apply,h]
  have he := congrArg (fun T => T x z) (hr σ)
  change R (x ∘ σ) (z ∘ σ) = R x z at he
  rw [he]

omit [Fintype W] [Fintype V] [DecidableEq A] [Fintype A] in
lemma SymmetricRows.scale {F : Matrix (A → W) V ℝ} (h : SymmetricRows F) (a : ℝ) :
    SymmetricRows (a • F) := by
  intro x v σ
  rw [Matrix.smul_apply,h,Matrix.smul_apply]

lemma SymmetricRows.witness [DecidableEq W] [DecidableEq V]
    {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    {R : Mat (A → W)} (hr : Invariant R) :
    SymmetricRows (ScaleAlgebra.witness R 1 F) := by
  rw [ScaleAlgebra.witness,act,inv_one,transpose_one,Matrix.mul_one]
  exact (h.action hr.inv).scale _

/-- The same marginal family is used for every cut. In particular its
partial traces are consistent on the nose. -/
structure Profile (D : Family A W) : Prop where
  adm : Admissible D
  tr : ∀ S, (D S).trace ≤ 1
  origin : ∃ ρ, D = marginals ρ

variable {D : Family A W}

lemma profile_marginals [Nonempty (A → W)] {ρ : Mat (A → W)} (hp : ρ.PosDef)
    (ht : ρ.trace ≤ 1) : Profile (marginals ρ) := by
  refine ⟨⟨fun S => marginal_pd S hp,fun S => ?_⟩,
    fun S => (marginal_trace S ρ).trans_le ht,ρ,rfl⟩
  have h := (frob_bound (marginal S ρ)).1
  rw [psd_eq (marginal_pd S hp).posSemidef,marginal_trace] at h
  exact (fnorm_iff zero_le_one).mpr (h.trans (pow_le_pow_left₀ hp.posSemidef.trace_nonneg ht _))

lemma Profile.block_trace (d : Profile D) (hp : Packing p) (he : covered p = E) :
    (blockTensor D E p).trace ≤ 1 := by
  induction p using Finset.induction_on generalizing E with
  | empty =>
    rw [← he,covered_empty,blockTensor_empty,trace_one]
    simp [Words]
  | @insert C p hc ih =>
    obtain ⟨hn,hp,hd⟩ := (Packing.insert_iff hc).mp hp
    have hu : Division E C (covered p) := ⟨hd,(covered_insert _ _).symm.trans he⟩
    rw [blockTensor_insert D hu hn,hu.trace_combine]
    exact (mul_le_of_le_one_right (d.adm.pd C).posSemidef.trace_nonneg (ih hp rfl)).trans
      (d.tr C)

lemma Profile.whole_trace (d : Profile D) (n : ℕ) :
    (whole n D).trace ≤ budget (Fintype.card A) := by
  rw [whole,trace_pull,assemble,trace_sum,← card_univ]
  refine le_trans ?_ (mass_bound n univ)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  rw [weightedBlock,trace_smul,smul_eq_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) (d.block_trace hp he)

def limit (n s : ℕ) := (portion n * blockWeight n s ^ 2)⁻¹

lemma limit_pos (n s : ℕ) : 0 < limit n s :=
  inv_pos.mpr (mul_pos (portion_pos n) (pow_pos (blockWeight_pos _ _) _))

/-- Test the cut slots against the operator obtained by tracing out the
complement with its assembled covariance. -/
def effect (n : ℕ) (D : Family A W) (Z : Mat (A → W)) (S : Finset A) :=
  response (pull (cutWords W S).symm Z) (assemble n D Sᶜ)

lemma effect_psd {Z : Mat (A → W)} (d : Admissible D) (hz : Z.PosSemidef)
    (n : ℕ) (S : Finset A) : (effect n D Z S).PosSemidef :=
  response_psd (pull_psd _ hz) (assemble_pd n d _).posSemidef

/-- An operator comparison on every subsystem. -/
def Controlled [DecidableEq W] (n : ℕ) (D : Family A W) (Z : Mat (A → W)) : Prop :=
  ∀ S : Finset A, Dom (effect n D Z S) ((4 * limit n S.card) • 1)

lemma effect_pair (n : ℕ) (D : Family A W) (Z : Mat (A → W)) (S : Finset A)
    (X : Mat (Words W S)) :
    ip (effect n D Z S) X =
      ip (pull (cutWords W S).symm Z) (X ⊗ₖ assemble n D Sᶜ) := by
  rw [ip_comm,effect,← probe_response,probe]

lemma effect_left {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    (n : ℕ) (D : Family A W) (S : Finset A) :
    symm W S * effect n D (F * Fᵀ) S = effect n D (F * Fᵀ) S := by
  ext x y
  apply congrFun (symm_fixed (v := (effect n D (F * Fᵀ) S).col y) ?_) x
  intro u σ
  unfold SymmetricRows at h
  simp only [effect,Matrix.col_apply,response,of_apply,pull_apply,Matrix.mul_apply,
    transpose_apply,cut_permute,h]

lemma projected_powerTest {F : Matrix (A → W) V ℝ} (h : SymmetricRows F) [DecidableEq W]
    (n : ℕ) (d : Admissible D) (S : Finset A) :
    let B := effect n D (F * Fᵀ) S
    projectTest (powerTest (limit n S.card) B) = powerTest (limit n S.card) B := by
  intro B
  let X := powerTest (limit n S.card) B
  have hx : X.PosSemidef :=
    (powerTest_valid (limit_pos _ _) (effect_psd d (cogram_psd _) _ _)).1
  have hl : symm W S * X = X := by
    unfold X powerTest order
    rw [Matrix.mul_smul,pow_succ',← Matrix.mul_assoc]
    have hh : symm W S * B = B := effect_left h n D S
    rw [hh]
  have hr : X * (symm W S)ᵀ = X := by
    apply Matrix.transpose_injective
    rw [transpose_mul,transpose_transpose,symm_of_psd hx,hl]
  change symm W S * X * (symm W S)ᵀ = X
  rw [hl,hr]

end LogRank.TangentAlgebra

