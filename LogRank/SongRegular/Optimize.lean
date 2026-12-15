module

public import LogRank.SongRegular.Descent

/-!
# Global construction and pointwise likelihood bound
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Adaptive
open Entropy Entropy.Law PowersEntropy Matrix Finset Real Gram
open scoped Classical Matrix ComplexOrder

variable {X α ι : Type} [Fintype X] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {a : X → α → ℝ} {p₀ p q : Law X} {R T : Mat α} {ε V : ℝ}

omit [DecidableEq α] in
lemma trace_second_le (a : X → α → ℝ) (p : Law X) (ha : ∀ x, IntegralRow (a x)) :
    (second p a).trace ≤ Fintype.card α := by
  simp only [second,projector,trace_sum,trace_smul,smul_eq_mul,trace_vecMulVec]
  refine p.E_le_of_forall_le (f := fun x => a x ⬝ᵥ a x) fun x _ => ?_
  rw [dot_sq]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans ?_
  · rcases ha x i with hi|hi|hi <;> rw [hi] <;> norm_num
  simp

lemma initial_upper (a : X → α → ℝ) (p₀ : Law X) (ha : ∀ x, IntegralRow (a x)) (V : ℝ)
    {N : ℝ} (hN : 0 < N) (hε : 0 < ε) (he : ε * N ≤ 1) :
    cost a p₀ p₀ ε V (N • 1) ≤ Fintype.card α := by
  have h := PowersRegular.logdet_trace (cov_pd a p₀ (PosDef.one.smul hN) hε)
  have hd := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  rw [cov,trace_add,smul_smul,trace_smul,trace_one,smul_eq_mul] at h
  rw [cost,show p₀.KL p₀ = 0 by simp only [KL,sub_self,E_const],mul_zero,zero_add,cov,smul_smul]
  linarith only [h,hd,trace_second_le a p₀ ha]

lemma log_correction {N : ℝ} (hN : 100 ≤ N) :
    -(8 * log N) ≤ log (((100 * N)⁻¹)^3) - log (4*N) := by
  have hn : 0 < N := by linarith
  rw [log_pow,log_inv,log_mul (by norm_num) hn.ne',log_mul (by norm_num) hn.ne']
  norm_num
  linarith only [log_le_log (by norm_num) hN,log_le_log (by norm_num) (show 4 ≤ N by linarith)]

lemma log_lower {N : ℝ} (hN : 100 ≤ N) : 1/2 ≤ log N := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (show (0:ℝ) < 2 by norm_num))
  rw [log_inv] at h
  linarith only [h,log_le_log (by norm_num) (show 2 ≤ N by linarith)]

lemma Stable.pointwise (h : Stable a p₀ p ε V R T) (hε : 0 < ε) (hV : 0 < V) {N : ℝ}
    (hN : 100 ≤ N) (hd : (Fintype.card α : ℝ) ≤ N)
    (hc : cost a p₀ p ε V R ≤ (Fintype.card α : ℝ) + 1/20)
    (hlo : (Fintype.card α : ℝ) * (-(8 * log N)) ≤ log (cov a p ε R).det) (x : X) :
    p x ≤ exp (16 * N / V * log N) * p₀ x := by
  rcases (p.nn x).eq_or_lt with hx|hx
  · rw [← hx]; exact mul_nonneg (exp_pos _).le (p₀.nn _)
  have hx₀ := h.ac x hx
  rw [← div_le_iff₀ hx₀,← log_le_iff_le_exp (div_pos hx hx₀),log_div hx.ne' hx₀.ne']
  apply le_of_mul_le_mul_left _ hV
  rw [← mul_assoc,mul_div_cancel₀ _ hV.ne']
  have hlog := log_lower hN
  have hscore : 0 ≤ PowersRegular.score T a 1 x := quad_nonneg PosSemidef.one _
  unfold cost at hc
  linarith only [hc,hlo,h.score_eq x hx,h.score_le hε,hscore,hd,hN,
    mul_le_mul_of_nonneg_right hlog (by linarith only [hN] : 0 ≤ N),
    mul_le_mul_of_nonneg_right hd (by linarith only [hlog] : 0 ≤ log N)]

/-- No compactness assertion for the variable ellipsoid is needed. We first
choose a near-minimum of the joint objective. Exact optimization on the
resulting fixed face then yields the stationarity identities. -/
theorem construct (a : X → α → ℝ) (p₀ : Law X) (ha : ∀ x, IntegralRow (a x))
    {N : ℝ} (hN : 100 ≤ N) (hd : (Fintype.card α : ℝ) ≤ N) (hV : 0 < V) (hv : V ≤ N) :
    ∃ (p : Law X) (ε : ℝ) (R T U : Mat α),
      0 < ε ∧ Stable a p₀ p ε V R T ∧ Fits a p ε R U ∧
      ∀ x, p x ≤ exp (16 * N / V * log N) * p₀ x := by
  let δ := (100 * N)⁻¹
  let ε := δ^3
  have hn : 0 < N := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/100 := by
    rw [show δ = (100 * N)⁻¹ from rfl,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have heq : δ * N = 1/100 := by unfold δ; field_simp
  have hε : 0 < ε := pow_pos hδ 3
  have he : ε * N ≤ 1 := by
    unfold ε
    rw [pow_succ,mul_assoc,heq]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hδ' 2) (by norm_num :
      (0:ℝ) ≤ 1/100)).trans (by norm_num)
  let s := { t : ℝ | ∃ (p : Law X) (R : Mat α), p.AC p₀ ∧ Cover a p R ∧ cost a p₀ p ε V R = t }
  have hs : cost a p₀ p₀ ε V (N • 1) ∈ s :=
    ⟨p₀,_,AC.refl _,initial_cover a p₀ ha hn hd,rfl⟩
  have hb : BddBelow s := by
    refine ⟨(Fintype.card α : ℝ) * (log ε - log (4*N)),?_⟩
    rintro _ ⟨p,R,hac,hc,rfl⟩
    exact (hc.lower hε hV hac hn hd).2
  obtain ⟨_,⟨q,R,hq,hc,rfl⟩,happrox⟩ := exists_lt_of_csInf_lt (s := s) ⟨_,hs⟩
    (show sInf s < sInf s + 1/20 by linarith)
  obtain ⟨p,T,h,hpq,_,hle⟩ := stable_exists a hq hc.pd hε hV
  have hclose := hle.trans happrox.le
  have hcov := hc.restrict hpq
  have hd' := (mul_le_mul_of_nonneg_left hd hδ.le).trans_eq heq
  have hv' := (mul_le_mul_of_nonneg_left hv hδ.le).trans_eq heq
  obtain ⟨U,hu⟩ := h.fits hcov hV hδ hδ' rfl hd' hv' (fun q S hac hS =>
    hclose.trans (add_le_add_left (csInf_le hb ⟨q,S,hac,hS,rfl⟩) _))
  refine ⟨p,ε,R,T,U,hε,h,hu,h.pointwise hε hV hN hd ?_ ?_⟩
  · exact hclose.trans (add_le_add_left ((csInf_le hb hs).trans (initial_upper a p₀ ha V hn hε he)) _)
  · exact (mul_le_mul_of_nonneg_left (log_correction hN) (Nat.cast_nonneg _)).trans
      (hcov.lower hε hV h.ac hn hd).1

end LogRank.SongZhang.Adaptive
