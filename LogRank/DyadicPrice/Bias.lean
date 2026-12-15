module
public import LogRank.DyadicPrice.Diagonal

/-! A zero-fiber alternative for the original and tilted probability measures. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w p : Law G} {N T : ℕ} {L : ℝ}

/-- A nonzero letter can occur on the diagonal only with a large multiplicative defect. -/
lemma Minimum.nonzero_mass (h : Minimum p w N T (1/L^10))
    (hb : ∀ x : G, x+x=0) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (hL : 1000 ≤ L) (htop : (topTime N:ℝ) ≤ L)
    (hz : ∑ a ∈ univ.erase 0, (exp (-price w N a))^2 ≤ 20/L^4)
    (hd : ∀ a, 0 < p a → D w a ≤ 48*L)
    {a : G} (ha : a ≠ 0) : tilt p w N a ≤ 192/L^8 := by
  have hp : 0 < L := by linarith
  rcases (tilt p w N).nn a |>.eq_or_lt with h₀|hx
  · rw [← h₀]; positivity
  have h₀ := single_le_sum (s := univ)
    (f := fun b => tilt p w N b * (k w N b a - 1)^2)
    (fun b _ => mul_nonneg ((tilt p w N).nn b) (sq_nonneg _)) (mem_univ a)
  have h₁ := h₀.trans (h.pointwise hn ht (by positivity) a)
  have h₂ : 1/L^10 * topTime N * D w a ≤ 48/L^8 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left htop (by positivity : 0 ≤ 1/L^10))
      (hd a (tilt_pos_iff.mp hx)) (D_nonneg h.pos a) (by positivity)).trans_eq ?_
    field_simp
  have h₃ : 1/4 ≤ (k w N a a - 1)^2 := by
    rw [k_diag hb]
    nlinarith only [price_decay hz hL ha]
  rw [show 192/L^8 = 4*(48/L^8) by ring]
  linarith only [h₁.trans h₂,mul_le_mul_of_nonneg_left h₃ hx.le]

lemma untilt (p w : Law G) (N : ℕ) (a : G) :
    tilt p w N a * exp (-price w N a) = p a / Z p w N := by
  rw [tilt_apply,exp_neg]
  have := Z_pos p w N
  field_simp

/-- Small normalizer implies small mass outside the trivial frequency. -/
theorem bias (hL : 1000 ≤ L)
    (hz : ∑ a ∈ univ.erase 0, (exp (-price w N a))^2 ≤ 20/L^4)
    (hm : ∀ a, a ≠ 0 → tilt p w N a ≤ 192/L^8) :
    (1 - p 0) / Z p w N ≤ 64/L^6 := by
  have hp : 0 < L := by linarith
  let s : Finset G := univ.erase 0
  have hs : ∑ a ∈ s, (tilt p w N a)^2 ≤ 192/L^8 := by
    calc
      _ ≤ ∑ a ∈ s, 192/L^8 * tilt p w N a :=
        sum_le_sum fun a ha => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hm _ (mem_erase.mp ha).1) ((tilt p w N).nn a)
      _ ≤ ∑ a, 192/L^8 * tilt p w N a :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun a _ _ => mul_nonneg (by positivity) ((tilt p w N).nn a))
      _ = _ := by rw [← mul_sum,Law.total,mul_one]
  have hc := (sum_mul_sq_le_sq_mul_sq s (fun a => tilt p w N a)
    (fun a => exp (-price w N a))).trans
      (mul_le_mul hs hz (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  simp only [untilt,s,← sum_div,sum_erase_eq_sub (mem_univ (0:G)),p.total] at hc
  have h₁ : (192/L^8)*(20/L^4) ≤ (64/L^6)^2 := by field_simp; norm_num
  rw [sub_div]
  exact le_of_sq_le_sq (hc.trans h₁) (by positivity)

end LogRank.Dyadic
