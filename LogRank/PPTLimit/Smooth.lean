module
public import LogRank.PPTLimit.Spec
public import LogRank.PPTEntropy.Mixture

/-!
# A binary perturbation of the message states
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Limit
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
lemma step_le (n : ℕ) : step n ≤ 1 := by
  rw [step,div_le_one (by positivity)]
  simp

lemma step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def coin (n : ℕ) : Law Bool where
  mass b := if b then step n else 1-step n
  nn b := by split; exact (step_pos n).le; exact sub_nonneg.mpr (step_le n)
  total := by simp

lemma coin_zero : Tendsto (fun n => (coin n).H) atTop (𝓝 0) := by
  have h₁ := continuous_negMulLog.continuousAt.tendsto.comp step_zero
  have h₂ := continuous_negMulLog.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1:ℝ))).sub step_zero)
  simp only [law_entropy,Fintype.sum_bool,coin,Bool.false_eq_true,↓reduceIte]
  simpa [Function.comp_def] using h₁.add h₂

def diagonalState (ν : Law I) : State I where
  A := diagonal (fun i => (ν i:ℂ))
  psd := PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨ν.nn i,rfl⟩
  tr := by rw [trace_diagonal,← Complex.ofReal_sum,ν.total,Complex.ofReal_one]

lemma diagonal_pos (ν : Law I) (h : ∀ i, 0 < ν i) : (diagonalState ν).A.PosDef :=
  PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨h i,rfl⟩

lemma full (ρ : State I) : ∃ U : State I, U.A.PosDef := by
  obtain ⟨i,_⟩ := ρ.spectrum.exists_pos
  have h : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  let ν : Law I := ⟨fun _ => (Fintype.card I:ℝ)⁻¹,fun _ => by positivity,by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h.ne']⟩
  exact ⟨diagonalState ν,diagonal_pos ν (fun _ => inv_pos.mpr h)⟩

def smooth (n : ℕ) (U ρ : State I) := mean (coin n) (fun b => if b then U else ρ)

omit [DecidableEq I] in
lemma smooth_A (n : ℕ) (U ρ : State I) :
    (smooth n U ρ).A = step n • U.A + (1-step n) • ρ.A := by
  simp only [smooth,mean,coin,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]

omit [DecidableEq I] in
lemma smooth_pos (n : ℕ) {U : State I} (hu : U.A.PosDef) (ρ : State I) :
    (smooth n U ρ).A.PosDef := by
  rw [smooth_A]
  exact (hu.smul (step_pos n)).add_posSemidef (ρ.psd.smul (sub_nonneg.mpr (step_le n)))

lemma entropy_upper (n : ℕ) (U ρ : State I) :
    (smooth n U ρ).H ≤ (coin n).H + (step n*U.H + (1-step n)*ρ.H) := by
  simpa only [smooth,Law.E,Fintype.sum_bool,coin,Bool.false_eq_true,↓reduceIte] using
    entropy_mix (coin n) (fun b => if b then U else ρ)

lemma entropy_lower (n : ℕ) (U ρ : State I) :
    step n*U.H + (1-step n)*ρ.H ≤ (smooth n U ρ).H := by
  simpa only [smooth,Law.E,Fintype.sum_bool,coin,Bool.false_eq_true,↓reduceIte] using
    concave (coin n) (fun b => if b then U else ρ)

omit [DecidableEq I] in
lemma state_eq {U V : State I} (h : U.A = V.A) : U = V := by
  cases U
  cases V
  congr

omit [DecidableEq I] in
lemma smooth_mean (μ : Law X) (n : ℕ) (U : State I) (ρ : X → State I) :
    mean μ (fun x => smooth n U (ρ x)) = smooth n U (mean μ ρ) := by
  apply state_eq
  rw [smooth_A]
  simp only [mean,smooth_A,smul_add,sum_add_distrib]
  congr 1
  · rw [← sum_smul,μ.total,one_smul]
  rw [Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma holevo_upper (μ : Law X) (n : ℕ) (U : State I) (ρ : X → State I) :
    holevo μ (fun x => smooth n U (ρ x)) ≤ (coin n).H + holevo μ ρ := by
  have hl := μ.E_mono (fun x _ => entropy_lower n U (ρ x))
  rw [Law.E_add,Law.E_const,Law.E_mul_left] at hl
  have he := mul_nonneg (step_pos n).le (holevo_nn μ ρ)
  unfold holevo at he ⊢
  rw [smooth_mean]
  linarith only [hl,entropy_upper n U (mean μ ρ),he]

end LogRank.PPT.Limit

