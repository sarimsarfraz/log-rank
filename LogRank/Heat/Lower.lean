module

public import LogRank.Heat.Information
public import LogRank.Heat.Scales
public import LogRank.Entropy.Affinity
public import LogRank.Entropy.Separate

/-!
# A truncated entropy lower bound for a noisy observation

For a forecast q, split the retained translates according to whether
their squared affinity with q is at least twice the separation threshold.
The heavy translates have total squared affinity at most two. For the
others, the divergence alone pays for the truncation up to log 2.
No sorting of posterior probabilities is required.
-/
@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]
  {L : ℝ} {F : Finset G} {w : Law G}

lemma corr_divergence {q : Law G} {a : G} (h : (w.shift a).AC q) :
    0 < w.corr q a ∧ -2 * log (w.corr q a) ≤ (w.shift a).KL q := by
  have hh (s : G) (hs : 0 < w s) : 0 < q (a+s) :=
    h _ (by rw [shift_apply, add_sub_cancel_left]; exact hs)
  refine ⟨w.corr_pos q a hh, ?_⟩
  rw [KL,E_shift]
  simpa only [shift_apply, add_sub_cancel_right, add_comm a] using w.corr_kl q a hh

lemma heavy_surprise {p a b : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hb : -2 * log a ≤ b) : p * min (-log p) L ≤ p * b + a^2 := by
  have hh := log_le_sub_one_of_pos (div_pos (pow_pos ha 2) hp)
  rw [log_div (pow_pos ha 2).ne' hp.ne', log_pow, Nat.cast_two] at hh
  have h : p * (2 * log a - log p) ≤ a^2 - p := by
    have he := mul_le_mul_of_nonneg_left hh hp.le
    rwa [mul_sub p (a^2 / p), mul_div_cancel₀ _ hp.ne', mul_one] at he
  linarith only [hp,h,mul_le_mul_of_nonneg_left hb hp.le,
    mul_le_mul_of_nonneg_left (min_le_left (-log p) L) hp.le]

lemma light_surprise {a b : ℝ} (ha : 0 < a) (hb : -2 * log a ≤ b)
    (hl : a ^ 2 < 2 * exp (-L)) : L ≤ b + 1 := by
  have h := log_le_log (pow_pos ha 2) hl.le
  rw [log_pow, Nat.cast_two, log_mul (by norm_num) (exp_pos _).ne', log_exp] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma trunc_forecast (p q : Law G)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → w.affinity (b-a) ≤ exp (-L))
    (hac : ∀ a, 0 < p a → (w.shift a).AC q) :
    p.E (fun a => min (-log (p a)) L) ≤
      p.E (fun a => (w.shift a).KL q) + 3 + p.prob (· ∉ F) * L := by
  let T := F.filter (fun a => 2 * exp (-L) ≤ w.corr q a ^ 2)
  have ht : T ⊆ F := filter_subset _ _
  have hc : ∑ a ∈ T, w.corr q a ^ 2 ≤ 2 :=
    w.heavy_corr q.nn q.total.le T (exp_pos (-L)).le
      (fun x hx y hy => hsep x (ht hx) y (ht hy)) (fun _ h => (mem_filter.mp h).2)
  have hpt (a : G) :
      p a * min (-log (p a)) L ≤ p a * (w.shift a).KL q + p a +
        (if a ∈ T then w.corr q a ^ 2 else 0) + (if a ∉ F then p a else 0) * L := by
    have hnn : 0 ≤ (if a ∈ T then w.corr q a ^ 2 else 0) := by split <;> positivity
    rcases (p.nn a).eq_or_lt with hp | hp
    · simp only [← hp, zero_mul, add_zero, zero_add, ite_self]
      exact hnn
    obtain ⟨ha,hb⟩ := corr_divergence (hac a hp)
    by_cases hf : a ∈ F
    · rw [ite_eq_right (not_not.mpr hf), zero_mul, add_zero]
      by_cases h : a ∈ T
      · rw [ite_eq_left h]
        linarith [heavy_surprise (L := L) hp ha hb]
      have hl : w.corr q a ^ 2 < 2 * exp (-L) :=
        lt_of_not_ge fun he => h (mem_filter.mpr ⟨hf,he⟩)
      rw [ite_eq_right h, add_zero]
      linarith only [mul_le_mul_of_nonneg_left
        ((min_le_right (-log (p a)) L).trans (light_surprise ha hb hl)) hp.le]
    rw [ite_eq_left hf]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans
      (le_add_of_nonneg_left (add_nonneg (add_nonneg
        (mul_nonneg hp.le (KL_nonneg (hac a hp))) hp.le) hnn))
  have hs := sum_le_sum (s := univ) fun a _ => hpt a
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, p.total,
    sum_ite_mem, univ_inter, ← sum_mul] at hs
  apply hs.trans
  refine add_le_add ?_ (le_of_eq (congrArg (· * L) ?_))
  · simp only [E]
    linarith only [hc]
  unfold prob
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ F <;> simp [hi]

variable {Ω B : Type} [Fintype Ω]

theorem trunc_info_separated (μ : Law Ω) (Y : Ω → B) (A : Ω → G)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → w.affinity (b-a) ≤ exp (-L)) :
    truncH μ Y A L ≤ info μ Y (fun x => w.shift (A x)) + 3 +
      (μ.push A).prob (· ∉ F) * L := by
  let K (x) := w.shift (A x)
  let p (x) := (posterior μ Y x).push A
  let q (x) := (posterior μ Y x).bind K
  have hac (x : Ω) (a) (ha : 0 < p x a) : (w.shift a).AC (q x) := by
    obtain ⟨y,hy,rfl⟩ := (push_pos_iff _ A _).mp ha
    exact ac_bind (posterior μ Y x) K hy
  have h := μ.E_mono fun x _ => trunc_forecast (p x) (q x) hsep (hac x)
  rw [E_add, E_add,E_const,E_mul_right] at h
  have h₁ : μ.E (fun x => (p x).E (fun a => min (-log (p x a)) L)) = truncH μ Y A L := by
    simp only [p,E_push]
    exact E_fiber μ Y (fun x y => min (-log ((posterior μ Y x).push A (A y))) L)
      (fun x y _ _ he => by rw [posterior_eq μ Y he])
  have h₂ : μ.E (fun x => (p x).E (fun a => (w.shift a).KL (q x))) = info μ Y K := by
    simp only [p,E_push]
    exact E_fiber μ Y (fun x y => (K y).KL (q x))
      (fun x y _ _ he => by unfold q; rw [posterior_eq μ Y he])
  have h₃ : μ.E (fun x => (p x).prob (· ∉ F)) = (μ.push A).prob (· ∉ F) := by
    simp only [p,prob_E,E_push,E_posterior]
  rwa [h₁,h₂,h₃] at h

omit [AddCommGroup G] in
lemma prob_off_set (p : Law G) {S : Finset G} (hs : ∀ a, 0 < p a → a ∈ S)
    (F : Finset G) : p.prob (· ∉ F) = ∑ a ∈ S \ F, p a := by
  unfold prob
  rw [← univ_inter (S \ F), ← sum_ite_mem]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S
  · simp [ha]
  have he : p a = 0 := le_antisymm (le_of_not_gt (mt (hs a) ha)) (p.nn a)
  simp [he]

namespace Kernel

variable {η : Law G} (W : Kernel η) {S : Finset G} {K d : ℝ} {t : ℕ}

lemma log_small (hK : 1 ≤ K) (hl : 1000 ≤ log K) :
    2 * (log K + 1) ≤ K ^ (1/10 : ℝ) := by
  have hp := zero_lt_one.trans_le hK
  let v := K ^ (1/20 : ℝ)
  have hv : 51 ≤ v := by
    unfold v
    rw [rpow_def_of_pos hp]
    linarith [add_one_le_exp (log K * (1/20))]
  have hh : log K ≤ v / (1/20) := log_le_rpow_div hp.le (by norm_num)
  rw [show (1/10:ℝ) = 1/20 + 1/20 by norm_num,rpow_add hp]
  change _ ≤ v*v
  nlinarith

lemma walk_entropy_bound (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : d ≤ log K)
    (ht : (t : ℝ) ≤ K ^ (2/5:ℝ)) (hs : ∀ x, 0 < η x → x ∈ S)
    (hcard : (S.card : ℝ) ≤ K ^ d) : 4 * (W.p t).H ≤ K ^ (3/5:ℝ) := by
  have hp := zero_lt_one.trans_le hK
  obtain ⟨x,hx⟩ := η.exists_pos
  have hS : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hs x hx⟩)
  have hh := (η.H_le_log_card S hs).trans (log_le_log hS hcard)
  rw [log_rpow hp] at hh
  have hstep : 4 * W.step.H ≤ (K ^ (1/10:ℝ)) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by linarith) (log_small hK hl) 2)
    nlinarith only [hl,W.entropy,hh,
      mul_le_mul_of_nonneg_right hd (log_nonneg hK)]
  calc
    _ ≤ 4 * (t * W.step.H) := mul_le_mul_of_nonneg_left (W.step.H_walk_le t) (by norm_num)
    _ = t * (4 * W.step.H) := by ring
    _ ≤ K ^ (2/5:ℝ) * (K ^ (1/10:ℝ)) ^ 2 := mul_le_mul ht hstep
      (mul_nonneg (by norm_num) W.step.H_nonneg) (by positivity)
    _ = _ := by rw [← rpow_mul_natCast hp.le, ← rpow_add hp]; norm_num

/-- A small family of differences of supported labels spans every
difference of high affinity. Counting both letters of each generator
costs at most the displayed power of K. -/
theorem affinity_generators (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : d ≤ log K)
    (ht : (t : ℝ) ≤ K ^ (2/5:ℝ)) (hs : ∀ x, 0 < η x → x ∈ S)
    (hcard : (S.card : ℝ) ≤ K ^ d) :
    ∃ D : Finset G, (∀ b ∈ D, ∃ x ∈ S, ∃ y ∈ S, b = x - y) ∧
      2 * (D.card : ℝ) ≤ K ^ (4/5:ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S, exp (-(log K / 10)) ≤ (W.p t).affinity (x-y) →
        x - y ∈ AddSubgroup.closure (D : Set G) := by
  obtain ⟨D,hD,hd',h⟩ := (W.p t).cover_affinity S (exp_pos (-(log K / 10))).le
  refine ⟨D,hD,?_,h⟩
  have hp := zero_lt_one.trans_le hK
  have he : exp (-(log K / 10)) = K ^ (-1/10 : ℝ) := by
    rw [rpow_def_of_pos hp]; congr 1; ring
  rw [he] at hd'
  apply le_of_mul_le_mul_right _ (show 0 < (K ^ (-1/10 : ℝ)) ^ 2 by positivity)
  calc
    _ ≤ 4 * (W.p t).H := by linarith only [hd']
    _ ≤ K ^ (3/5:ℝ) := W.walk_entropy_bound hK hl hd ht hs hcard
    _ = _ := by rw [← rpow_mul_natCast hp.le, ← rpow_add hp]; norm_num

lemma small_leak (hK : 1 ≤ K) (hl : 1000 ≤ log K) {m : ℝ} (hm : 2*m ≤ K ^ (4/5:ℝ)) :
    K ^ (1/100:ℝ) * (m / (K/2)) * (log K / 10) ≤ 1 := by
  have hp := zero_lt_one.trans_le hK
  have hlog : log K / 10 ≤ K ^ (1/10:ℝ) := by linarith [log_small hK hl]
  rw [show m / (K/2) = 2 * m / K by ring, ← mul_div_assoc (K ^ (1/100:ℝ)) (2*m) K,
    div_mul_eq_mul_div,
    div_le_iff₀ hp,one_mul]
  calc
    _ ≤ K ^ (1/100:ℝ) * K ^ (4/5:ℝ) * K ^ (1/10:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hlog (by linarith)
        (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hp, ← rpow_add hp]
      exact (rpow_le_rpow_of_exponent_le hK (show (1/100:ℝ) + 4/5 + 1/10 ≤ 1 by
        norm_num)).trans_eq (rpow_one _)

/-- A translated observation recovers all but a constant amount of
truncated entropy under the stated marginal density bound. -/
theorem truncH_le_info_half (μ : Law Ω) (F : Ω → B) (A : Ω → G)
    (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : d ≤ log K)
    (ht : (t : ℝ) ≤ K ^ (2/5:ℝ)) (hs : ∀ x, 0 < η x → x ∈ S)
    (hcard : (S.card : ℝ) ≤ K ^ d) (hnf : NoFold η S (K/2))
    (hdom : ∀ a, μ.push A a ≤ K ^ (1/100:ℝ) * η a) :
    truncH μ F A (log K / 10) ≤ info μ F (fun x => (W.p t).shift (A x)) + 4 := by
  obtain ⟨D,hD,hc,hh⟩ := W.affinity_generators hK hl hd ht hs hcard
  obtain ⟨T,hT,hinj,hleak⟩ := hnf D hD
  have hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      (W.p t).affinity (b-a) ≤ exp (-(log K / 10)) := by
    intro a ha b hb hne
    exact le_of_not_gt fun h => hne
      (hinj b hb a ha (hh b (hT hb) a (hT ha) h.le)).symm
  have hs' (a) (ha : 0 < μ.push A a) : a ∈ S := by
    apply hs
    by_contra! hn
    exact ha.not_ge ((hdom a).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))
  have hcost : (μ.push A).prob (· ∉ T) * (log K / 10) ≤ 1 := by
    rw [prob_off_set _ hs' T]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) (small_leak hK hl hc)
    refine (sum_le_sum (fun a _ => hdom a)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hleak (by positivity)
  exact (trunc_info_separated μ F A hsep).trans (by linarith only [hcost])

theorem truncH_le_info (μ : Law Ω) (F : Ω → B) (A : Ω → G)
    (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : d ≤ log K)
    (ht : (t : ℝ) ≤ K ^ (2/5:ℝ)) (hs : ∀ x, 0 < η x → x ∈ S)
    (hcard : (S.card : ℝ) ≤ K ^ d) (hnf : NoFold η S K)
    (hdom : ∀ a, μ.push A a ≤ K ^ (1/100:ℝ) * η a) :
    truncH μ F A (log K / 10) ≤ info μ F (fun x => (W.p t).shift (A x)) + 4 := by
  refine W.truncH_le_info_half μ F A hK hl hd ht hs hcard ?_ hdom
  intro D hD
  obtain ⟨T,hT,hinj,hleak⟩ := hnf D hD
  exact ⟨T,hT,hinj,hleak.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))⟩

end Kernel
end LogRank.Heat
