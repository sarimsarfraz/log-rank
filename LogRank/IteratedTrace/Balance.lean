module
public import LogRank.IteratedTrace.Cost
public import LogRank.MultiplicativeWalk.Cost

/-! Balancing a dyadic rank reduction against a cube-root estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}


open Real

/-- The optimal scale up to a uniform constant. The last argument
is the communication cost per scale, before the dyadic multiplier. -/
def bound (d h : ℕ) (A : ℝ) :=
  ((d:ℝ) * (log (2*d))^21 * A^h) ^ (1/((3:ℝ)+h))

lemma log_pos' (hd : 1 ≤ d) : 0 < log (2*(d:ℝ)) :=
  lt_of_lt_of_le (by norm_num) (MultiplicativeWalk.log_rank hd)

lemma bound_pos (hd : 1 ≤ d) {A : ℝ} (ha : 0 < A) (h : ℕ) :
    0 < bound d h A := by
  have := log_pos' hd
  unfold bound
  positivity

lemma bound_pow (hd : 1 ≤ d) {A : ℝ} (ha : 0 < A) (h : ℕ) :
    bound d h A ^ (3+h) = (d:ℝ) * (log (2*d))^21 * A^h := by
  have := log_pos' hd
  unfold bound
  rw [one_div,show (3:ℝ)+h = ↑(3+h:ℕ) by push_cast; rfl]
  exact rpow_inv_natCast_pow (by positivity) (by omega)

lemma round {z : ℝ} (hz : 1 < z) :
    ∃ a : ℕ, z ≤ (2:ℝ)^a ∧ (2:ℝ)^a ≤ 2*z := by
  let a := Nat.clog 2 ⌈z⌉₊
  have h : 1 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa)
  have ha : 0 < a := Nat.clog_pos (by decide) h
  refine ⟨a,?_,?_⟩
  · exact (Nat.le_ceil z).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈z⌉₊)
  have he : (2:ℝ)^a.pred < z := by
    exact_mod_cast Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self 2 h)
  rw [show (2:ℝ)^a = (2:ℝ)^a.pred * 2 by rw [← pow_succ,show a.pred+1 = a from Nat.succ_pred_eq_of_pos ha]]
  linarith

lemma low_balance (hd : 1 ≤ d) {A : ℝ} (ha : 0 < A) (hz : bound d h A ≤ A) :
    (d:ℝ)*log (2*d)^21 ≤ bound d h A ^ 3 := by
  have hp := bound_pos hd ha h
  apply le_of_mul_le_mul_right _ (pow_pos ha h)
  rw [← bound_pow hd ha, pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hz _) (by positivity)

lemma high_balance (hd : 1 ≤ d) {A : ℝ} (ha : 0 < A)
    (hz : bound d h A / A ≤ (2:ℝ)^a) :
    ((d / (2^a)^h : ℕ) : ℝ) * log (2*d)^21 ≤ bound d h A ^ 3 := by
  let z := bound d h A
  have hp : 0 < z := bound_pos hd ha h
  have he : z ≤ (2:ℝ)^a*A := (div_le_iff₀ ha).mp hz
  have hl : ((d / (2^a)^h : ℕ) : ℝ) * ((2:ℝ)^a)^h ≤ (d:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self d ((2^a)^h)
  have hg := log_pos' hd
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : 0 < (2:ℝ)^a*A) h)
  calc
    _ = (((d / (2^a)^h : ℕ) : ℝ) * ((2:ℝ)^a)^h)*log (2*d)^21*A^h := by rw [mul_pow]; ring
    _ ≤ (d:ℝ)*log (2*d)^21*A^h := by gcongr
    _ = z^3*z^h := by rw [← pow_add]; exact (bound_pow hd ha h).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he _) (by positivity)

end LogRank.IteratedTrace
