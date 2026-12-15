module
public import LogRank.ParkMany.Bound

/-! Many-input bounds in the sum-of-products form used by the moment argument. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w p : Law G} {N T : ℕ} {L : ℝ}

theorem zero_bound (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hr : Regular p w N T L) (hb : ∀ a : G, a+a=0) (hw : ∀ a, 0 < w a)
    (hn : 1 ≤ N) (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (hq : (w.walk (topTime N)).H ≤ L^12)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29)
    (hu : (Fintype.card I:ℝ) ≤ L) :
    (∑ x : I → G with ∑ j, x j = 0, ∏ j, exp (-price w N (x j))) ≤ exp 1 := by
  have h := bound I hr hb hw hn hL htop ht hq he hu 0
  rw [D_zero,mul_zero,zero_div,add_zero] at h
  simp only [mass,fiber,zero_weight] at h
  refine h.trans (exp_le_exp.mpr ?_)
  have hp : 0 < L := by linarith
  rw [div_le_one (by positivity)]
  exact (mul_le_mul (show 10 ≤ L by linarith)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3) (by positivity) hp.le).trans_eq
      (pow_succ' _ 3).symm

end LogRank.Park.Many
