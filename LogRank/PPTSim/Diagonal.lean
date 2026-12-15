module
public import LogRank.PPTSim.Compare

/-! An information lower bound from the diagonal event and an upper bound on each marginal atom. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable {μ : Law X} {p : Law (X × X)} {m : ℝ}

lemma marginal_pos (hc : Coupling μ p) {z : X × X} (hz : 0 < p z) :
    0 < μ z.1 * μ z.2 := by
  rcases z with ⟨i,j⟩
  have h₁ : p (i,j) ≤ μ i := (single_le_sum (f := fun y => p (i,y))
    (fun _ _ => p.nn _) (mem_univ j)).trans_eq (hc.1 i)
  have h₂ : p (i,j) ≤ μ j := (single_le_sum (f := fun x => p (x,j))
    (fun _ _ => p.nn _) (mem_univ i)).trans_eq (hc.2.1 j)
  exact mul_pos (hz.trans_le h₁) (hz.trans_le h₂)

def tilt (μ : Law X) (m : ℝ) (z : X × X) :=
  μ z.1 * μ z.2 * (if z.1 = z.2 then m else 1)

lemma tilt_pos (hc : Coupling μ p) (hm : 0 < m) {z : X × X} (hz : 0 < p z) :
    0 < tilt μ m z := mul_pos (marginal_pos hc hz) (by split <;> positivity)

lemma tilt_sum (hm : 1 ≤ m) (hμ : ∀ x, μ x ≤ 1/m) :
    ∑ z, tilt μ m z ≤ 2-1/m := by
  have hp := zero_lt_one.trans_le hm
  have he (i j : X) : tilt μ m (i,j) =
      μ i * μ j + (if i = j then μ i * (m-1) * μ i else 0) := by
    simp only [tilt]
    split <;> first | (subst j; ring) | ring
  rw [Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,Finset.sum_ite_eq,mem_univ,ite_true,
    ← Finset.mul_sum,μ.total,mul_one]
  have h : ∑ i, μ i * (m-1) * μ i ≤ 1 * (m-1) * (1/m) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hμ i)
      (mul_nonneg (μ.nn i) (sub_nonneg.mpr hm))).trans_eq ?_
    rw [← Finset.sum_mul,← Finset.sum_mul,μ.total]
  exact (add_le_add le_rfl h).trans_eq (by field_simp; ring)

lemma log_tilt (hc : Coupling μ p) (hm : 0 < m) :
    p.E (fun z => log (tilt μ m z) - log (p z)) =
      log m - p.E mismatch * log m - info μ p := by
  rw [info,mul_comm (p.E mismatch) (log m)]
  have he := p.E_congr (f := fun z => log (tilt μ m z) - log (p z))
    (g := fun z => log m - log m * mismatch z - (log (p z) - log (μ z.1 * μ z.2)))
    (fun z hz => by
      unfold tilt mismatch
      rw [log_mul (marginal_pos hc hz).ne' (by split <;> positivity)]
      split <;> simp only [log_one,mul_zero,mul_one] <;> ring)
  rw [he,Law.E_sub,Law.E_sub,Law.E_const,Law.E_mul_left]

lemma log_tilt_sum {n : ℕ} (hn : 2 ≤ n) : 3 * log (2-1/(n:ℝ)) ≤ 2 * log n := by
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [hh]
  have hi : 1/(n:ℝ) ≤ 1 := (div_le_one hp).mpr (by linarith only [hh])
  have hv : 0 < 2-1/(n:ℝ) := by linarith only [hi]
  have he : (2-1/(n:ℝ))^3 ≤ (n:ℝ)^2 := by
    rcases eq_or_lt_of_le hn with h|h
    · subst n
      norm_num
    have h' : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n from h)
    exact (pow_le_pow_left₀ hv.le (sub_le_self _ (by positivity)) 3).trans
      ((by norm_num : (2:ℝ)^3 ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) h' 2))
  have h := log_le_log (by positivity) he
  rw [log_pow,log_pow] at h
  exact_mod_cast h

lemma info_lower {n : ℕ} (hn : 2 ≤ n) (hμ : ∀ i, μ i ≤ 1/(n:ℝ))
    (hc : Coupling μ p) (hp : p.E mismatch ≤ 1/16) :
    log n ≤ 4 * info μ p := by
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ n := by linarith only [h₂]
  have h₀ := zero_lt_one.trans_le h₁
  have hnn (z : X × X) : 0 ≤ tilt μ n z := mul_nonneg (mul_nonneg (μ.nn _) (μ.nn _))
    (by split <;> positivity)
  have he := p.log_sum _ hnn (fun _ => tilt_pos hc h₀)
  obtain ⟨x,hx⟩ := p.exists_pos
  have ht := (tilt_pos hc h₀ hx).trans_le (single_le_sum (fun j _ => hnn j) (mem_univ x))
  rw [log_tilt hc h₀] at he
  linarith only [he,log_le_log ht (tilt_sum h₁ hμ),log_tilt_sum hn,
    mul_le_mul_of_nonneg_right hp (log_nonneg h₁),log_nonneg h₁]

end LogRank.PPT.Sim
