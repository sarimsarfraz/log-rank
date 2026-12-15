module
public import LogRank.DyadicCND.Diagonal
public import LogRank.DyadicSquare.Main

/-!
# A signed square obstruction under two explicit kernel tests
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Cross

lemma optimize {X B D : ℝ} (hB : 0 < B)
    (h : ∀ s : ℝ, 0 ≤ s → 2*s*X ≤ 4*B*(D+s^2)) :
    X ≤ 4*B*√D := by
  rcases le_total X 0 with h₀|h₀
  · exact h₀.trans (by positivity)
  let s := X / (4*B)
  have hx : 4*B*s = X := mul_div_cancel₀ _ (by positivity)
  have he := h s (by unfold s; positivity)
  rw [← hx] at he ⊢
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*B)
  linarith only [he]

lemma comparison {p w : Law G} {N : ℕ} {u : G → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hsw : SplitSandwich p w N) (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    (∑ t, form w N u t) - (∑ t, square w N u t) ≤ 4 * B * √(defect p w N) := by
  refine optimize hB fun s hs => ?_
  have hh := sum_le_sum (s := univ) fun t _ => row hs hf hsw hu t
  simp only [← mul_sum (a := 2*s), ← mul_sum (a := 4*B), sum_sub_distrib,
    charge_total hu] at hh
  exact hh

end Cross

theorem cross_obstruction {p w : Law G} {N : ℕ} {u : G → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hk : KernelPositive p w N) (hsw : SplitSandwich p w N)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    1 - (∑ t, (∑ a, k w N a (t-a) * u a * u (t-a))^2) ≤
      4 * B * √(defect p w N) := by
  have hh := (sub_le_sub (Cross.one_le_form hu hk) le_rfl).trans
    (Cross.comparison hB hf hsw hu)
  simpa only [Cross.square, Cross.weight, Cross.pair, mul_assoc] using hh

variable {f : G → Bool} {w : Law (freq f)} {N T r : ℕ} {B L : ℝ}

theorem signed_obstruction (hG : ∀ x : G, x + x = 0) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hk : KernelPositive (spectrum f) w N) (hsw : SplitSandwich (spectrum f) w N) :
    1 - (1 / Z (spectrum f) w N)^2 ≤ 4 * B * √(defect (spectrum f) w N) := by
  have hh := cross_obstruction hB hf hk hsw (signed_sq w N hG)
  simp_rw [signed_square w N hG] at hh
  simpa [ite_pow] using hh

theorem signed_obstruction_scale
    (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hk : KernelPositive (spectrum f) w N) (hsw : SplitSandwich (spectrum f) w N) :
    1 - (1 / Z (spectrum f) w N)^2 ≤ 28 * B / L^4 := by
  have hh : √(defect (spectrum f) w N) ≤ 7 / L^4 := by
    refine (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    apply (signed_defect hG h hr hs hL hl htop hn ht).trans
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine (signed_obstruction hG hB hf hk hsw).trans
    ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*B)).trans_eq ?_)
  ring

end LogRank.Dyadic
