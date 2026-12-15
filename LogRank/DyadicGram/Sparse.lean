module
public import LogRank.DyadicGram.Scale

/-!
# The off-diagonal price operator on every sparse input
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Gram
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

open Moments
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {r N T : ℕ} {L : ℝ} {p w : Law G}

lemma rate_pos (hr : 2 ≤ r) (hL : 1000 ≤ L) : 0 < rate r L := by
  have hp : 0 < L := by linarith
  have h : 0 < log (2*(r:ℝ)) := by linarith [log_two_le r (by omega)]
  unfold rate
  positivity

/-- The estimate is for all outputs, without compression on the output side. -/
def Restricted (v : G → ℝ) (r : ℕ) (K : ℝ) : Prop :=
  ∀ (S : Finset G), S.card ≤ r → ∀ f : G → ℝ, (∀ x, f x ≠ 0 → x ∈ S) →
    sq (step v f) ≤ K^2 * sq f

theorem restricted (hreg : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (hq : (w.walk (topTime N)).H ≤ L^12)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29)
    (hr : 2 ≤ r) (hl : log (2*(r:ℝ)) ≤ L) :
    Restricted (off w N) r (rate r L) := by
  obtain ⟨n,b,h₁,h₂,hmb,he₁,he₂⟩ := choices hr hL hl
  have hp := power_bound hreg hb hw hn hL htop ht hq he
    (show 1 ≤ 2*n by omega) h₂ hmb
  have hp' : 0 < (b:ℝ) := by exact_mod_cast h₂
  intro S hS f hf
  have hx : S.card * power (off w N) (2*n) 0 ≤ (rate r L)^(2*n) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he₂ (2*n))
    rw [div_pow,le_div_iff₀ (by positivity),mul_assoc,mul_comm (power _ _ _)]
    exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg S.card)).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (exp_pos _).le).trans he₁)
  refine le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (mul_nonneg (sq_nonneg _) (sq_nn _))
    ((sparse_power hb _ _ S hf h₁).trans ?_)
  rw [mul_pow,mul_comm ((rate r L ^ 2)^n),← pow_mul]
  exact mul_le_mul_of_nonneg_left hx (pow_nonneg (sq_nn _) _)

/-- Every minimizing regular noise under the stated sparsity assumptions
gives the sparse operator estimate. -/
theorem minimal (hreg : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hm : Minimum p w N T (1/L^10))
    (hn : 1 ≤ N) (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (ht' : (T:ℝ) ≤ 2*L^16)
    (hr : 2 ≤ r) (hl : log (2*(r:ℝ)) ≤ L)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r) :
    Restricted (off w N) r (rate r L) :=
  restricted hreg hb hm.pos hn hL htop ht (hm.entropy_top hr hs hL htop hl)
    (hm.entropy_outer hr hs hL htop hl ht') hr hl

/-- A matrix-style expression for the binary group operator with zero diagonal. -/
lemma off_apply (hb : ∀ x : G, x+x=0) (w : Law G) (N : ℕ) (f : G → ℝ) (x : G) :
    step (off w N) f x = ∑ a, (if x = a then 0 else exp (-price w N (x+a))) * f a := by
  unfold step
  rw [← sum_shift x (fun z => off w N z * f (x-z))]
  refine sum_congr rfl fun a _ => ?_
  have hn : -a = a := neg_eq_iff_add_eq_zero.mpr (hb _)
  have he : x+a=0 ↔ x=a := by rw [← eq_neg_iff_add_eq_zero,hn]
  simp only [off,cut,he,show x-(x+a) = a by rw [sub_add_cancel_left,hn]]

end LogRank.Dyadic.Gram
