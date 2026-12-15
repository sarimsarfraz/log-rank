module
public import LogRank.DyadicPrice.Bound

/-! The zero-sum fiber bounds the reciprocal price away from the trivial character. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w p : Law G} {N T : ℕ} {L : ℝ}

lemma k_diag (hb : ∀ x : G, x+x=0) (w : Law G) (N : ℕ) (a : G) :
    k w N a a = exp (-price w N a) := by
  rw [k,hb,price_zero]
  congr 1
  ring

lemma exp_small (hL : 1000 ≤ L) : exp (10/L^4) ≤ 1 + 20/L^4 := by
  have hp : 0 < L := by linarith
  have hl : 10/L^4 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact (show 10*2 ≤ L by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have hh : 0 < 1 - 10/L^4 := by linarith
  refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith only [hl])).trans ?_
  rw [div_le_iff₀ hh,show 20/L^4 = 2*(10/L^4) by ring]
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 10/L^4)]

theorem Regular.zero_fiber (hr : Regular p w N T L)
    (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hL : 1000 ≤ L) (ht : L^16 ≤ (T:ℝ))
    (hq : (w.walk (topTime N)).H ≤ L^12)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29) :
    ∑ a ∈ univ.erase 0, (exp (-price w N a))^2 ≤ 20/L^4 := by
  have h := hr.log_mass hb hw hn hL ht hq he 0
  simp only [D_zero,zero_div,mul_zero,add_zero,zero_add] at h
  have h₀ := ((log_le_iff_le_exp (splitMass_pos w N 0)).mp h).trans (exp_small hL)
  have hs (a : G) : 0-a = a := (zero_sub a).trans (neg_eq_of_add_eq_zero_right (hb a))
  simp only [splitMass,hs,k_diag hb] at h₀
  rw [sum_erase_eq_sub (mem_univ _),price_zero,neg_zero,exp_zero,one_pow]
  linarith only [h₀]

lemma price_decay (hz : ∑ a ∈ univ.erase 0, (exp (-price w N a))^2 ≤ 20/L^4)
    (hL : 1000 ≤ L) {a : G} (ha : a ≠ 0) :
    exp (-price w N a) ≤ 1/2 := by
  have hh := (single_le_sum (s := univ.erase 0) (f := fun a => exp (-price w N a)^2)
    (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨ha,mem_univ _⟩)).trans hz
  have hl : 20/L^4 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact (show 20*4 ≤ L by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  nlinarith only [hh.trans hl]

end LogRank.Dyadic
