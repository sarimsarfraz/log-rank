module
public import LogRank.Heat.Basic

/-!
# A positive, finite substitute for a Poisson walk

Starting from a small smoothing of the point mass at zero, repeatedly
average it with the previous law after one reference step. Successive
differences shrink geometrically, so after finitely many iterations the
pointwise domination by twice the current law holds exactly.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {A : Type} [Fintype A] (p q : Law A)

/-- Binary mixture with its two weights displayed. -/
def bary {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b = 1) : Law A where
  mass x := a * p x + b * q x
  nn x := add_nonneg (mul_nonneg ha (p.nn _)) (mul_nonneg hb (q.nn _))
  total := by rw [sum_add_distrib,← mul_sum,← mul_sum,p.total,q.total,mul_one,mul_one,ht]

theorem bary_apply {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b = 1) (x : A) :
    p.bary q ha hb ht x = a * p x + b * q x := rfl

theorem E_bary {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b = 1) (f : A → ℝ) :
    (p.bary q ha hb ht).E f = a * p.E f + b * q.E f := by
  simp only [E,bary_apply,add_mul,mul_assoc,mul_sum,sum_add_distrib]

private theorem lower_log {a : ℝ} (ha : 0 < a) (hd : ∀ x, a * p x ≤ q x) :
    log a - p.H ≤ p.E (fun x => log (q x)) := by
  rw [sub_eq_add_neg,← p.E_log,← p.E_const (log a),← p.E_add]
  refine p.E_mono fun x hx => ?_
  rw [← log_mul ha.ne' hx.ne']
  exact log_le_log (mul_pos ha hx) (hd x)

theorem H_bary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : a+b = 1) :
    (p.bary q ha.le hb.le ht).H ≤ a * p.H + b * q.H + 1 := by
  let d := p.bary q ha.le hb.le ht
  have hp := mul_le_mul_of_nonneg_left (p.lower_log d ha fun x =>
    le_add_of_nonneg_right (mul_nonneg hb.le (q.nn x))) ha.le
  have hq := mul_le_mul_of_nonneg_left (q.lower_log d hb fun x =>
    le_add_of_nonneg_left (mul_nonneg ha.le (p.nn x))) hb.le
  have hl (x : ℝ) (hx : 0 < x) : x * (-log x) ≤ 1 - x := by
    simpa using log_ratio x 1 hx.le zero_le_one (fun _ => zero_lt_one)
  rw [H,E_bary]
  dsimp only [d] at hp hq
  linarith [hl _ ha,hl _ hb]

end Entropy.Law

namespace Heat
open Entropy Entropy.Law

variable {G : Type} [Fintype G] [AddCommGroup G]

private lemma initial (G : Type) [Fintype G] [AddCommGroup G] :
    ∃ d : Law G, (∀ q, 0 < d q) ∧ 1/2 ≤ d 0 ∧ d.H ≤ 2 := by
  let N := (Fintype.card G : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hN' : 0 < N := zero_lt_one.trans_le hN
  let b := 1 / (N+1)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ha : 0 < 1 - b := by linarith
  let d := (atom (0 : G)).bary (uniform G) ha.le hb.le (sub_add_cancel 1 b)
  refine ⟨d,?_,?_,?_⟩
  · intro q
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le ((atom (0 : G)).nn q))
      (mul_pos hb (one_div_pos.mpr hN'))
  · have hd : d 0 = (1-b)*1 + b*(1/N) := by simp [d,bary_apply,atom,uniform_apply,N]
    rw [hd,mul_one]
    exact le_add_of_le_of_nonneg (by linarith) (mul_nonneg hb.le (one_div_nonneg.mpr hN'.le))
  refine ((atom (0:G)).H_bary (uniform G) ha hb (sub_add_cancel 1 b)).trans ?_
  have hu := (uniform G).H_le_log_card univ fun x _ => mem_univ _
  rw [card_univ] at hu
  have hl : (uniform G).H ≤ N + 1 :=
    hu.trans ((log_le_sub_one_of_pos hN').trans (by linarith))
  have h := mul_le_mul_of_nonneg_left hl hb.le
  have he : b * (N+1) = 1 := one_div_mul_cancel (by linarith)
  rw [H_atom,mul_zero,zero_add]
  linarith

private def smooth (η d : Law G) : ℕ → Law G
  | 0 => d
  | n+1 => d.bary (η ⊛ smooth η d n)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

private lemma smooth_apply (η d : Law G) (n : ℕ) (q : G) :
    smooth η d (n+1) q = 1/2 * d q + 1/2 * (η ⊛ smooth η d n) q := rfl

private lemma smooth_lower (η d : Law G) (n : ℕ) (q : G) :
    1/2 * d q ≤ smooth η d n q := by
  cases n with
  | zero => exact mul_le_of_le_one_left (d.nn _) (by norm_num)
  | succ n => exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ((η ⊛ smooth η d n).nn q))

private lemma smooth_entropy (η d : Law G) (hd : d.H ≤ 2) (n : ℕ) :
    (smooth η d n).H ≤ η.H + 6 := by
  induction n with
  | zero => rw [smooth]; linarith [η.H_nonneg]
  | succ n ih =>
    refine (d.H_bary (η ⊛ smooth η d n) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)).trans ?_
    linarith [η.H_conv_le (smooth η d n)]

private lemma smooth_diff (η d : Law G) (n : ℕ) (q : G) :
    smooth η d (n+1) q - smooth η d n q ≤ 1 / 2^n := by
  induction n generalizing q with
  | zero => simp only [pow_zero,div_one]; linarith [(smooth η d 1).le_one q,(smooth η d 0).nn q]
  | succ n ih =>
    have h := η.E_le_of_forall_le (f := fun x => smooth η d (n+1) (q-x) - smooth η d n (q-x))
      (fun x _ => ih (q-x))
    rw [E_sub] at h
    rw [smooth_apply,smooth_apply η d n,conv_apply,conv_apply,pow_succ,← div_div]
    linarith

theorem exists_kernel (η : Law G) : Nonempty (Kernel η) := by
  obtain ⟨d,hd,h0,hH⟩ := initial G
  obtain ⟨q,_,hq⟩ := univ.exists_min_image d.mass univ_nonempty
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / d q) (by norm_num : (1:ℝ) < 2)
  have hu := (div_lt_iff₀ (hd q)).mp hn
  have hm : 1 / (2:ℝ)^n ≤ d q := (div_le_iff₀' (by positivity)).mpr hu.le
  have hstay (m) : 1/4 ≤ smooth η d m 0 := by linarith [smooth_lower η d m 0]
  refine ⟨⟨smooth η d (n+1),fun x =>
    (mul_pos (by norm_num) (hd x)).trans_le (smooth_lower _ _ _ _),
    hstay _,?_,?_,smooth_entropy η d hH _⟩⟩
  · intro x
    have hl := η.mul_le_conv (smooth η d n) x 0
    rw [add_zero] at hl
    rw [smooth_apply]
    linarith [mul_le_mul_of_nonneg_left (hstay n) (η.nn x),hd x]
  intro x
  have h := smooth_diff η d (n+1) x
  rw [smooth_apply,pow_succ,← div_div] at h
  linarith [hm.trans (hq x (mem_univ x))]

def kernel (η : Law G) : Kernel η := Classical.choice (exists_kernel η)

end Heat
end LogRank
