module
public import LogRank.DyadicNoise.Pointwise
public import LogRank.DyadicNoise.Trial

/-!
# Charging one letter at the initial scale

Dissipation controls the exponential moment, even without a binary group.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N T : ℕ} {ε : ℝ}

lemma diss_nonneg (w : Law G) (N : ℕ) (a b : G) : 0 ≤ diss w N a b :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (by positivity) (decay_nonneg _ _ _))
    (Nat.cast_nonneg _)

lemma decay_le_mul_diss (w : Law G) (hn : 1 ≤ N) (a b : G) :
    decay w a b ≤ N * diss w N a b := by
  have hh := single_le_sum (f := fun i : ℕ => (2:ℝ)^i * decay (w.walk (2^i)) a b)
    (fun _ _ => mul_nonneg (by positivity) (decay_nonneg _ _ _)) (mem_range.mpr hn)
  rw [diss, mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  simpa using hh

lemma Minimum.letter_charge (h : Minimum p w N T ε) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (he : 0 ≤ ε) (hsmall : (N : ℝ) * ε * topTime N ≤ 1) (a b : G) :
    tilt p w N a * decay w a b ≤ D w b := by
  let μ := tilt p w N
  have hh : μ a * diss w N a b ≤ μ.E (fun z => diss w N z b) :=
    single_le_sum (f := fun z => μ z * diss w N z b)
      (fun z _ => mul_nonneg (μ.nn _) (diss_nonneg _ _ _ _)) (mem_univ a)
  calc
    _ ≤ μ a * (N * diss w N a b) :=
      mul_le_mul_of_nonneg_left (decay_le_mul_diss w hn a b) (μ.nn _)
    _ = (N:ℝ) * (μ a * diss w N a b) := mul_left_comm _ _ _
    _ ≤ (N:ℝ) * (ε * topTime N * D w b) :=
      mul_le_mul_of_nonneg_left (hh.trans (h.diss_bound ht he b)) (Nat.cast_nonneg _)
    _ = (N:ℝ) * ε * topTime N * D w b := by ring
    _ ≤ D w b := mul_le_of_le_one_left (D_nonneg h.pos _) hsmall

lemma exp_le_phi (x : ℝ) : exp x ≤ 2 * (phi x + 1) := by
  have hh : exp (x/2) * exp (x/2) = exp x := by rw [← exp_add, add_halves]
  nlinarith [phi_square x, sq_nonneg (exp (x/2) - 2)]

lemma ratio_self (hw : ∀ x, 0 < w x) (a : G) :
    w.E (ratio w a a) = w.E (fun z => exp (log (w z) - log (w (z+a)))) := by
  rw [E, E, ← sum_shift a (fun z => w z * exp (log (w z) - log (w (z+a))))]
  refine sum_congr rfl fun z _ => ?_
  rw [add_comm a z, exp_sub, exp_log (hw _), exp_log (hw _), ratio]
  have hz := hw z
  have hzz := hw (z+a+a)
  field_simp

lemma exp_le_decay_self (hw : ∀ x, 0 < w x) (a : G) :
    exp (D w a) ≤ 2 * (decay w a a + 1) := by
  rw [D_eq]
  apply (exp_E w _).trans
  rw [← ratio_self hw, ← E_const w (1:ℝ), decay, ← E_add, ← E_mul_left]
  refine w.E_mono fun z _ => ?_
  simpa only [exp_log (ratio_pos hw _ _ _)] using exp_le_phi (log (ratio w a a z))

end LogRank.Dyadic
