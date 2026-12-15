module
public import LogRank.ScaleBalance.Variation
public import LogRank.ScaleTransfer.Concentration
public import LogRank.Heat.Laws

/-! Restriction to bounded labels and stability under further changes of law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open Entropy.Law ScaleTransfer
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

variable {Θ : Mat V}

lemma Variation.likelihood (h : Variation p₀ p K s q t) (hp : p.AC p₀)
    (hk : 0 ≤ K) : Change p₀ p (p.KL p₀ + K/2) := by
  intro x
  rcases (p.nn x).eq_or_lt with hx|hx
  · rw [← hx]
    exact mul_nonneg (exp_pos _).le (p₀.nn _)
  have h₀ := hp x hx
  rw [← log_le_log_iff hx (mul_pos (exp_pos _) h₀),log_mul (exp_pos _).ne' h₀.ne',log_exp]
  linarith only [h.score x hx,mul_nonneg hk (sq_nonneg (vnorm (s x)))]

lemma bounded_mass (hs : hs2 (sample p s) = 1) :
    1/2 ≤ p.prob (fun x => vnorm (s x) ≤ 2) := by
  rw [sample_sq] at hs
  have h : p.E (fun x => 1 - vnorm (s x)^2 / 2) ≤
      p.prob (fun x => vnorm (s x) ≤ 2) := by
    rw [prob_E]
    apply E_mono
    intro x _
    split
    · nlinarith [sq_nonneg (vnorm (s x))]
    · nlinarith
  rw [E_sub,E_const,show p.E (fun x => vnorm (s x)^2 / 2) =
    2⁻¹ * p.E (fun x => vnorm (s x)^2) by
      simp only [div_eq_inv_mul,E_mul_left],hs] at h
  linarith

/-- Both sides use one reference second moment, before trimming and changing law. -/
structure Matched (μ : Law X) (s : X → V → ℝ) (Θ : Mat V) (b : ℝ) : Prop where
  bound : ∀ x, 0 < μ x → vnorm (s x) ≤ 2
  close : ∀ ρ : Law X, Change μ ρ b → nuclear (second ρ s - Θ) ≤ 8/b

lemma Variation.stable (h : Variation p₀ p K s q t)
    (ht : hs2 (sample q t) = 1) (hb : 1 ≤ b) (hK : b^4 ≤ K)
    (hρ : Change p ρ (1+b)) :
    nuclear (second ρ s - second q t) ≤ 8/b := by
  have hb₀ : 0 < b := by linarith
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hh := h.deviation ρ hρ.ac
  have he : ρ.KL p ≤ 1 + b := by
    simpa only [log_exp] using KL_le_log (exp_pos _) hρ
  have hf : 2 * ρ.KL p ≤ K * (2/b)^2 := by
    calc
      _ ≤ 4*b^2 := by nlinarith
      _ = b^4 * (2/b)^2 := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  have hj := le_of_mul_le_mul_left (hh.trans hf) hk
  rw [← ht] at hj
  have hr := procrustes (sample ρ s) (sample q t) (by positivity) hj
  rw [sample_gram,sample_gram,fnorm,ht,sqrt_one] at hr
  exact hr.trans (by field_simp; linarith)

theorem Variation.trim (h : Variation p₀ p K s q t) (hp : p.AC p₀)
    (hs : hs2 (sample p s) = 1) (ht : hs2 (sample q t) = 1)
    (hb : 1 ≤ b) (hK : b^4 ≤ K) :
    ∃ μ : Law X, μ.AC p ∧ Change p₀ μ (p.KL p₀ + K/2 + 1) ∧
      Matched μ s (second q t) b := by
  let A := fun x => vnorm (s x) ≤ 2
  have ha : 1/2 ≤ p.prob A := bounded_mass hs
  have ha' : 0 < p.prob A := by linarith
  have hc : Change p (p.condition A) 1 := by
    apply (change_condition A ha').mono
    have he := log_le_log (by norm_num) ha
    rw [log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),log_one] at he
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨_,hc.ac,(h.likelihood hp (le_trans (by positivity) hK)).trans hc,
    fun x hx => ((p.condition_pos_iff A ha' x).mp hx).2,
    fun ρ hρ => h.stable ht hb hK (hc.trans hρ)⟩

end LogRank.ScaleBalance
