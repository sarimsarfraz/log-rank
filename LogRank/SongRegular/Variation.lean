module

public import LogRank.SongRegular.Stationary

/-!
# A finite two-sided perturbation inequality for signed moments
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Adaptive
open Entropy Entropy.Law PowersEntropy Matrix Finset Real Gram
open scoped Classical Matrix ComplexOrder

variable {X α ι : Type} [Fintype X] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {a : X → α → ℝ} {p₀ p q : Law X} {R T : Mat α} {ε V : ℝ}

variable {f : X → ℝ} {t : ℝ}

/-- Signed moment in the direction of a perturbation of the law. -/
def mixed (p : Law X) (a : X → α → ℝ) (f : X → ℝ) : Mat α :=
  ∑ x, (p x * f x) • projector (a x)

omit [DecidableEq α] [Fintype α] in
lemma mixed_symm (p : Law X) (a : X → α → ℝ) (f : X → ℝ) :
    (mixed p a f)ᵀ = mixed p a f := by
  simp only [mixed,transpose_sum,transpose_smul,projector,transpose_vecMulVec]

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] in
lemma map_mixed (a : X → α → ℝ) (p : Law X) (f : X → ℝ) (U : Matrix ι α ℝ) :
    U * mixed p a f * Uᵀ = mixed p (fun x => U *ᵥ a x) f := by
  simp only [mixed,projector,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

lemma small_step (f : X → ℝ) :
    ∃ t : ℝ, 0 < t ∧ (∀ x, 0 < 1 + t * f x) ∧ (∀ x, 0 < 1 + (-t) * f x) := by
  let M := 1 + ∑ x, |f x|
  have hm : 0 < M := by unfold M; positivity
  have h (x) : |M⁻¹ * f x| < 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hm),inv_mul_lt_iff₀ hm,mul_one]
    have hl := single_le_sum (s := univ) (f := fun x => |f x|) (fun x _ => abs_nonneg _) (mem_univ x)
    unfold M
    linarith only [hl]
  exact ⟨M⁻¹,inv_pos.mpr hm,fun x => by linarith only [(abs_lt.mp (h x)).1],
    fun x => by linarith only [(abs_lt.mp (h x)).2]⟩

omit [DecidableEq α] [Fintype α] in
lemma perturb (a : X → α → ℝ) (hf : p.E f = 0) (ht : ∀ x, 0 < 1 + t * f x) :
    ∃ q : Law X, q.AC p ∧ q.KL p ≤ t^2 * p.E (fun x => (f x)^2) ∧
      second q a = second p a + t • mixed p a f := by
  have htot : ∑ x, p x * (1 + t * f x) = 1 := by
    change p.E (fun x => 1 + t * f x) = 1
    rw [E_add,E_const,E_mul_left,hf,mul_zero,add_zero]
  let q : Law X := ⟨_,fun x => mul_nonneg (p.nn x) (ht x).le,htot⟩
  have hq (x) : q x = p x * (1 + t * f x) := rfl
  have hac : q.AC p := fun x hx => (mul_pos_iff_of_pos_right (ht x)).mp hx
  refine ⟨q,hac,?_,?_⟩
  · have he : q.E (fun x => t * f x) =
        t * p.E f + t^2 * p.E (fun x => (f x)^2) := by
      simp only [Law.E,hq,Finset.mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [hf,mul_zero,zero_add] at he
    rw [← he,KL]
    refine q.E_mono fun x hx => ?_
    rw [hq,log_mul (hac x hx).ne' (ht x).ne']
    linarith only [log_le_sub_one_of_pos (ht x)]
  · simp only [second,mixed,hq,Finset.smul_sum,smul_smul,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [← add_smul]; congr 1; ring

lemma Stable.perturb (h : Stable a p₀ p ε V R T) (hε : 0 < ε) (hV : 0 < V)
    (hf : p.E f = 0) (ht : ∀ x, 0 < 1 + t * f x) :
    let B := 1 + t • (T * mixed p a f * Tᵀ)
    B.PosDef ∧ B.trace - Fintype.card α - log B.det ≤
      V * (t^2 * p.E (fun x => (f x)^2)) := by
  obtain ⟨q,hq,hkl,hq'⟩ := Adaptive.perturb a hf ht
  have he : 1 + t • (T * mixed p a f * Tᵀ) = T * cov a q ε R * Tᵀ := by
    rw [← h.white,cov,cov,hq',← add_assoc,Matrix.mul_add T (_ + _),Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul]
  dsimp only
  rw [he]
  exact ⟨(PowersRegular.logdet_whiten (cov_pd a q h.pd hε) (cov_pd a p h.pd hε) h.white).1,
    (h.shift q hq).trans (mul_le_mul_of_nonneg_left hkl hV.le)⟩

/-- Applying the determinant inequality to opposite perturbations avoids
differentiating the objective twice. -/
lemma logdet_pair {H : Mat α} (hs : Hᵀ = H) (h₁ : (1 + t • H).PosDef)
    (h₂ : (1 + (-t) • H).PosDef) :
    log (1 + t • H).det + log (1 + (-t) • H).det ≤ -(t^2 * hs2 H) := by
  have hl := PowersRegular.logdet_tangent h₁ h₂
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,trace_add,trace_add,trace_add,trace_one,trace_smul,trace_smul,trace_smul,
    trace_smul] at hl
  simp only [smul_eq_mul] at hl
  rw [hs2_trace,hs]
  linarith only [hl]

lemma Stable.variation (h : Stable a p₀ p ε V R T) (hε : 0 < ε) (hV : 0 < V)
    (hf : p.E f = 0) :
    hs2 (T * mixed p a f * Tᵀ) ≤ 2 * V * p.E (fun x => (f x)^2) := by
  obtain ⟨t,ht,hp,hm⟩ := small_step f
  obtain ⟨hp₁,hp₂⟩ := h.perturb hε hV hf hp
  obtain ⟨hm₁,hm₂⟩ := h.perturb hε hV hf hm
  have hs : (T * mixed p a f * Tᵀ)ᵀ = T * mixed p a f * Tᵀ := by
    rw [transpose_mul,transpose_transpose,transpose_mul,mixed_symm,Matrix.mul_assoc]
  have hl := logdet_pair hs hp₁ hm₁
  rw [trace_add,trace_one,trace_smul,smul_eq_mul] at hp₂ hm₂
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  linarith only [hl,hp₂,hm₂]

end LogRank.SongZhang.Adaptive
