module
public import LogRank.BalanceWalk.Basic

/-!
# Approximate additivity of insertion divergences

If r is the law with two prescribed letters, u and v each prescribe
one, and p prescribes none, the log-sum inequality gives

    exp(KL(r‖p) − KL(r‖u) − KL(r‖v)) ≤ ∑ uv/p.

When letters are sampled independently, the right hand side has mean
at most one. Data processing then gives the same control using the two
single insertion divergences at the original time. A chain rule and
convexity bound the mean logarithmic deficit by a telescoping difference.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceWalk
open Entropy Entropy.Law Finset Real
open scoped Classical
variable {M : Type} [Fintype M]

lemma overlap_bound {r p u v : Law M} (hp : r.AC p) (hu : r.AC u) (hv : r.AC v) :
    exp (r.KL p - r.KL u - r.KL v) ≤ ∑ x, u x * v x / p x := by
  let w (x : M) := u x * v x / p x
  have hn (x : M) : 0 ≤ w x := div_nonneg (mul_nonneg (u.nn x) (v.nn x)) (p.nn x)
  have h (x : M) (hx : 0 < r x) : 0 < w x := div_pos (mul_pos (hu x hx) (hv x hx)) (hp x hx)
  obtain ⟨x,hx⟩ := r.exists_pos
  have hpos : 0 < ∑ y, w y := (h _ hx).trans_le (single_le_sum (f := w) (fun y _ => hn y) (mem_univ x))
  refine (le_log_iff_exp_le hpos).mp (le_trans ?_ (r.log_sum w hn h))
  rw [KL,KL,KL,← E_sub,← E_sub]
  refine le_of_eq (r.E_congr fun y hy => ?_)
  unfold w
  rw [log_div (mul_pos (hu y hy) (hv y hy)).ne' (hp y hy).ne', log_mul (hu y hy).ne' (hv y hy).ne']
  ring

variable [AddCommMonoid M] (θ : Law M)

def defect (t : ℕ) (a b : M) := jointD θ t (a+b) - singleD θ t b - singleD θ t a

lemma contract (t : ℕ) (a : M) {b : M} (hb : 0 < θ b) :
    (inserted θ t (a+b)).KL (inserted θ (t+1) a) ≤ singleD θ t b := by
  rw [← insert_add]
  exact KL_push_le (insert_ac θ _ hb) (a + ·)

lemma exp_defect (t : ℕ) {a b : M} (ha : 0 < θ a) (hb : 0 < θ b) :
    exp (defect θ t a b) ≤
      ∑ x, inserted θ (t+1) a x * inserted θ (t+1) b x / MonoidHeat.walk θ (t+2) x := by
  have hu := insert_add_ac θ t a hb
  have hv := insert_add_ac θ t b ha
  have he := contract θ t b ha
  rw [add_comm b a] at hv he
  refine le_trans ?_ (overlap_bound (hu.trans (insert_ac θ (t+1) ha)) hu hv)
  exact exp_le_exp.mpr (sub_le_sub (sub_le_sub_left (contract θ t a hb) _) he)

lemma E_exp_defect (t : ℕ) : θ.E (fun a => θ.E (fun b => exp (defect θ t a b))) ≤ 1 := by
  let W := MonoidHeat.walk θ (t+2)
  let P := inserted θ (t+1)
  have hmean (x : M) : θ.E (fun a => P a x) = W x :=
    congrArg (fun q : Law M => q x) (bind_inserted θ (t+1))
  refine (θ.E_mono (fun _ ha => θ.E_mono fun _ hb => exp_defect θ t ha hb)).trans ?_
  change θ.E (fun a => θ.E (fun b => ∑ x, P a x * P b x / W x)) ≤ 1
  simp only [div_eq_mul_inv,E_sum,E_mul_right,E_mul_left,hmean]
  refine le_trans (sum_le_sum (fun x _ => ?_)) W.total.le
  rcases (W.nn x).eq_or_lt with h|h
  · simp [← h]
  rw [mul_assoc,mul_inv_cancel₀ h.ne',mul_one]

lemma E_jointD (t : ℕ) :
    2 * θ.E (singleD θ (t+1)) ≤ θ.E (fun a => θ.E (fun b => jointD θ t (a+b))) := by
  let K (a b : M) := (inserted θ t (a+b)).KL (inserted θ (t+1) a)
  have hc (a : M) :
      θ.E (fun b => jointD θ t (a+b)) = θ.E (K a) + singleD θ (t+1) a := by
    have he := θ.KL_chain (fun b => inserted θ t (a+b)) (MonoidHeat.walk θ (t+2))
    rw [bind_add] at he
    exact he
  have hd (b : M) (hb : 0 < θ b) :
      singleD θ (t+1) b ≤ θ.E (fun a => K a b) := by
    have he := θ.KL_convex (fun a => inserted θ t (a+b)) (inserted θ (t+1))
      (fun a _ => insert_add_ac θ t a hb)
    have ht : θ.bind (fun a => inserted θ t (a+b)) = inserted θ (t+1) b := by
      simp_rw [add_comm _ b]
      exact bind_add θ t b
    rw [ht,bind_inserted] at he
    exact he
  simp_rw [hc]
  rw [E_add,E_comm θ θ K,two_mul]
  exact add_le_add (θ.E_mono hd) le_rfl

lemma E_neg_defect (t : ℕ) :
    -(θ.E fun a => θ.E (defect θ t a)) ≤
      2 * (θ.E (singleD θ t) - θ.E (singleD θ (t+1))) := by
  unfold defect
  simp only [E_sub,E_const]
  linarith only [E_jointD θ t]

end LogRank.BalanceWalk
