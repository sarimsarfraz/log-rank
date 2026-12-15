module
public import LogRank.DyadicPrice.Regular
public import LogRank.DyadicNoise.Main

/-! Complete fibers of weighted binary addition, including every off-support decomposition. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w p : Law G} {N T : ℕ} {L : ℝ}

lemma penalty_bound {e d t : ℝ} (hL : 1000 ≤ L) (he : e ≤ 2*L^12 + d)
    (hd : 0 ≤ d) (ht : L^16 ≤ t) :
    32/15 * (2/L^11 + e/t) ≤ 10/L^4 + 3*d/L^16 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hv : 2/L^11 ≤ 2/L^4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hl (by decide))
  have hu : e/t ≤ 2/L^4 + d/L^16 := by
    have ht' : 0 < t := (by positivity : 0 < L^16).trans_le ht
    refine (div_le_div_of_nonneg_right he ht'.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ht).trans_eq ?_
    rw [add_div,show 2*L^12 / L^16 = 2/L^4 by field_simp]
  rw [mul_div_assoc (3:ℝ),show 10/L^4 = 5*(2/L^4) by ring]
  linarith only [hu,hv,show 0 ≤ d/L^16 by positivity,show 0 ≤ 2/L^4 by positivity]

theorem Regular.log_mass (hr : Regular p w N T L)
    (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hL : 1000 ≤ L) (ht : L^16 ≤ (T:ℝ))
    (hq : (w.walk (topTime N)).H ≤ L^12)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29) (h : G) :
    log (splitMass w N h) ≤ D w h / N + (10/L^4 + 3*D w h/L^16) := by
  have hp : 0 < L := by linarith
  have ht' : 1 ≤ T := Nat.cast_pos.mp ((by positivity : 0 < L^16).trans_le ht)
  refine (hr.split_loss hb hw hn hL ht' he h).trans
    (add_le_add le_rfl (penalty_bound hL ?_ (D_nonneg hw h) ht))
  exact (splits_entropy w N h hw hn).trans
    (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num)) le_rfl)

lemma fee_absorb (hL : 1000 ≤ L) {d : ℝ} (hd : 0 ≤ d) (hn : 1 ≤ N)
    (htop : (topTime N : ℝ) ≤ L) :
    d / N + (10/L^4 + 3*d/L^16) ≤ 1 + 2*d/N := by
  have hp : 0 < L := by linarith
  have hl : 1 ≤ L := by linarith
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh : (N:ℝ) ≤ L := (show (N:ℝ) ≤ topTime N by exact_mod_cast le_topTime N).trans htop
  have h₁ : 10/L^4 ≤ 1 := (div_le_one (by positivity)).mpr
    ((show 10 ≤ L by linarith).trans (le_self_pow₀ hl (by decide)))
  have h₂ : (3:ℝ)*N ≤ L^16 := by
    refine (mul_le_mul (show 3 ≤ L by linarith) hh hn'.le hp.le).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ hl (by decide)
  have h₃ : 3*d/L^16 ≤ d/N := by
    rw [div_le_div_iff₀ (by positivity) hn',mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h₂ hd).trans_eq (mul_comm _ _)
  rw [mul_div_assoc (2:ℝ)]
  linarith only [h₁,h₃]

/-- The sum on the left includes all a in the ambient group. -/
theorem Regular.full_fiber (hr : Regular p w N T L)
    (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L) (ht : L^16 ≤ (T:ℝ))
    (hq : (w.walk (topTime N)).H ≤ L^12)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29) (h : G) :
    ∑ a, k w N a (h-a)^2 ≤ exp (1 + 2*D w h/N) :=
  (log_le_iff_le_exp (splitMass_pos w N h)).mp
    ((hr.log_mass hb hw hn hL ht hq he h).trans
      (fee_absorb hL (D_nonneg hw _) hn htop))

end LogRank.Dyadic
