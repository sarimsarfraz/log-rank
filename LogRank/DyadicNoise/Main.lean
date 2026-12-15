module
public import LogRank.DyadicNoise.Bounds
public import LogRank.DyadicNoise.Minimum

/-!
# Variational dyadic walks at the numerical scales
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N T r : ℕ} {L : ℝ}

lemma le_topTime (N : ℕ) : N ≤ topTime N := by
  unfold topTime
  have h := (N-1).lt_two_pow_self
  omega

lemma dyadic_budget (hL : 1 ≤ L) (htop : (topTime N : ℝ) ≤ L) :
    (N:ℝ) * (1/L^10) * topTime N ≤ 1 := by
  rw [mul_right_comm, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ L*L := mul_le_mul ((show (N:ℝ) ≤ topTime N by exact_mod_cast le_topTime N).trans htop)
      htop (Nat.cast_nonneg _) (by positivity)
    _ ≤ L^10 := by rw [← sq]; exact pow_le_pow_right₀ hL (by decide)

theorem Minimum.support_bounds (h : Minimum p w N T (1/L^10)) (hr : 2 ≤ r)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r)
    (hp : ∀ a, 0 < p a → 1 / (2 * (r:ℝ))^2 ≤ p a)
    (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) :
    (∀ a, 0 < p a → D w a ≤ 48 * log (2 * (r:ℝ))) ∧
    (∀ a b, 0 < p a → 0 < p b → D w (a+b) ≤ 168 * log (2 * (r:ℝ))) :=
  h.bounds hr hs hp hn ht (by positivity) (dyadic_budget (by linarith) htop)

theorem Minimum.entropy_top (h : Minimum p w N T (1/L^10)) (hr : 2 ≤ r)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r)
    (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L) (hl : log (2 * (r:ℝ)) ≤ L) :
    (w.walk (topTime N)).H ≤ L^12 := by
  have h₁ : 1 ≤ L := by linarith
  have hx : 1/L^10 * (topTime N:ℝ) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact htop.trans (le_self_pow₀ h₁ (by decide))
  have hq : 1/L^10 / 2 * (w.walk (topTime N)).H ≤ 20 * L := by
    refine le_trans ?_ ((h.bound hr hs (by positivity) hx).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num)))
    refine le_trans ?_ (le_add_of_nonneg_left (logZ_nonneg h.pos p N))
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (H_nonneg _))
  have h₂ : 0 < L := by linarith
  field_simp at hq
  calc
    _ ≤ 40 * L^11 := by linarith
    _ ≤ L * L^11 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := (pow_succ' L 11).symm

theorem Minimum.entropy_outer (h : Minimum p w N T (1/L^10)) (hr : 2 ≤ r)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r)
    (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (hT : (T:ℝ) ≤ 2*L^16) :
    ((w.walk (topTime N)).walk T).H ≤ L^29 := by
  calc
    _ ≤ T * (w.walk (topTime N)).H := H_walk_le _ _
    _ ≤ 2 * L^16 * L^12 :=
      mul_le_mul hT (h.entropy_top hr hs hL htop hl) (H_nonneg _) (by positivity)
    _ = 2 * L^28 := by rw [mul_assoc, ← pow_add]
    _ ≤ L * L^28 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := (pow_succ' L 28).symm

end LogRank.Dyadic

#print axioms LogRank.Dyadic.exists_minimum
#print axioms LogRank.Dyadic.Minimum.stationary
#print axioms LogRank.Dyadic.Minimum.bound
#print axioms LogRank.Dyadic.Minimum.pointwise
#print axioms LogRank.Dyadic.Minimum.support_bounds
#print axioms LogRank.Dyadic.Minimum.entropy_top
#print axioms LogRank.Dyadic.Minimum.entropy_outer
