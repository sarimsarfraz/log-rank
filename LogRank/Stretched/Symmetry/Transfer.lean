module

public import LogRank.Stretched.Strong
public import LogRank.Heat.RowsMass

/-!
# Comparing strong positions under transposition

The product identity for posterior masses is valid even when some
totals are impossible. The only lower bounds used for one direction of
the comparison are on one original posterior, one refreshed posterior
outside a small exceptional set, and one weak average.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched.Symmetry
open Heat Heat.Rows Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G) {n d D : ℕ}
  {K L : ℝ}

lemma transpose (n : ℕ) (q x a z : G) :
    p η n q x * p η n (q-a+z) z * p η n (q-x+z) a =
    p η n q a * p η n (q-x+z) z * p η n (q-a+z) x := by
  simp only [p,add_sub_cancel_right,show q-x+z-a = q-a+z-x by abel,div_eq_mul_inv]
  ring

/-- Exceptional fresh mass for replacing the entry a in a tuple of sum q. -/
def refresh (n : ℕ) (L : ℝ) (q a : G) : ℝ :=
  η.prob (fun z => p η n (q-a+z) z < exp (-(10*L)))

lemma refresh_compare (hn : 1 ≤ n) {q x a : G} (hx : exp (-L) ≤ p η n q x) :
    (exp (-L) * exp (-(10*L))) * F η n (q-x) a ≤
      F η n (q-a) x + (exp (-L) * exp (-(10*L))) * refresh η n L q a := by
  let c := exp (-L) * exp (-(10*L))
  have hc : 0 < c := by unfold c; positivity
  unfold F refresh
  rw [prob_E,← E_mul_left,← E_mul_left,← E_add]
  refine η.E_mono fun z _ => ?_
  split
  · rw [mul_one]
    exact le_trans (mul_le_of_le_one_right hc.le (p_le_one η hn _ _))
      (le_add_of_nonneg_left (p_nn η _ _ _))
  next hz =>
    rw [mul_zero,add_zero]
    calc
      _ ≤ p η n q x * p η n (q-a+z) z * p η n (q-x+z) a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hx (le_of_not_gt hz) (exp_pos _).le (p_nn η _ _ _))
          (p_nn η _ _ _)
      _ = _ := transpose η n q x a z
      _ ≤ _ := mul_le_of_le_one_left (p_nn η _ _ _)
        ((mul_le_of_le_one_left (p_nn η _ _ _) (p_le_one η hn _ _)).trans (p_le_one η hn _ _))

theorem transfer (h : Scale d D n K L) {q x a : G} (hx : exp (-L) ≤ p η n q x)
    (hr : refresh η n L q a ≤ exp (-2*L)) (hf : exp (-L) ≤ F η n (q-x) a) :
    K ^ (-(1/50:ℝ)) ≤ F η n (q-a) x := by
  have hn : 1 ≤ n := le_trans (by decide) h.n_two
  have he := refresh_compare η hn (a := a) hx
  have h0 : 0 ≤ exp (-L) * exp (-(10*L)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hf h0
  have h2 := mul_le_mul_of_nonneg_left hr h0
  have h3 : 2 * exp (-2*L) ≤ exp (-L) := absorb_exp (by linarith only [h.L1])
  have h4 : 2 * exp (-100*L) ≤ exp (-L + -(10*L) + -L) :=
    absorb_exp (by linarith only [h.L1])
  rw [exp_add,exp_add] at h4
  linarith only [h.weak_scale,h1,h2,mul_le_mul_of_nonneg_left h3 h0,h4,he]

end LogRank.Stretched.Symmetry
