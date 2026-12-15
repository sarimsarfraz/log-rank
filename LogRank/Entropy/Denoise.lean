module

public import LogRank.Entropy.Affinity

/-!
# Conditional entropy from a noisy forecast

Construct a code on each sum fiber directly, without normalizing the
conditional input distribution. The labels outside the separated set
are assigned the cost of a uniform code. For the rest, the affinity
estimate bounds the coding cost by the relative entropy of the forecast.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] [AddCommGroup A] (p u w : Law A)

/-- Gibbs' inequality applied to the code for the first sample given the sum. -/
theorem cond_code (β : A → A → ℝ) (h₀ : ∀ z x, 0 ≤ β z x)
    (h₁ : ∀ z, ∑ x, β z x ≤ 4)
    (h₂ : ∀ x y, 0 < p x → 0 < u y → 0 < β (x+y) x) :
    p.H + u.H - (p ⊛ u).H ≤
      p.E (fun x => u.E (fun y => -log (β (x+y) x))) + 3 := by
  let W := fun x y => (p ⊛ u) (x+y) * β (x+y) x
  have hW : ∑ x, ∑ y, W x y ≤ 4 := by
    calc
      _ = ∑ x, ∑ z, (p ⊛ u) z * β z x :=
        sum_congr rfl fun x _ => sum_shift x (fun z => (p ⊛ u) z * β z x)
      _ = (p ⊛ u).E (fun z => ∑ x, β z x) := by rw [sum_comm]; simp only [E,mul_sum]
      _ ≤ _ := (p ⊛ u).E_le_of_forall_le fun z _ => h₁ z
  have h : p.E (fun x => u.E (fun y => log ((p ⊛ u) (x+y)) -
      (-log (β (x+y) x)) - log (p x) - log (u y))) ≤
      ∑ x, ∑ y, (W x y - p x * u y) := by
    simp only [E,mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have hn : 0 ≤ W x y := mul_nonneg ((p ⊛ u).nn _) (h₀ _ _)
    rcases (p.nn x).eq_or_lt with hx|hx
    · simpa [← hx]
    rcases (u.nn y).eq_or_lt with hy|hy
    · simpa [← hy]
    have he := log_ratio _ _ (mul_nonneg hx.le hy.le) hn
      (fun _ => mul_pos (p.conv_pos u hx hy) (h₂ _ _ hx hy))
    unfold W at he ⊢
    rw [log_mul (p.conv_pos u hx hy).ne' (h₂ _ _ hx hy).ne',
        log_mul hx.ne' hy.ne'] at he
    linarith
  simp only [E_sub,E_const,sum_sub_distrib,← mul_sum,u.total,mul_one,p.total] at h
  unfold H
  rw [E_conv]
  linarith

private def code (F S : Finset A) (d : ℕ) (b : A → ℝ) (x : A) : ℝ :=
  if x ∈ F then (w.corr b x ^ 2 / 2)^d else if x ∈ S then 1/(S.card:ℝ) else 0

private theorem code_nn (F S : Finset A) (d : ℕ) (b : A → ℝ) (x : A) :
    0 ≤ w.code F S d b x := by
  unfold code
  split_ifs <;> positivity

private theorem code_pos {F S : Finset A} {d : ℕ} {b : A → ℝ} {x : A}
    (hx : x ∈ S) (hb : ∀ s, 0 < w s → 0 < b (x+s)) :
    0 < w.code F S d b x := by
  have hr : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have hc := w.corr_pos b x hb
  unfold code
  rw [ite_eq_left hx]
  split <;> positivity

private theorem code_total {F S : Finset A} {d : ℕ} {b : A → ℝ} {δ : ℝ}
    (hr : 0 < (S.card : ℝ)) (hFS : F ⊆ S)
    (hδ : 0 ≤ δ) (hsmall : S.card * δ^d ≤ 1) (hd : 1 ≤ d)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → w.affinity (y-x) ≤ δ)
    (hb : ∀ z, 0 ≤ b z) (ht : ∑ z, b z ≤ 1) :
    ∑ x, w.code F S d b x ≤ 4 := by
  calc
    _ ≤ ∑ x, ((if x ∈ F then (w.corr b x ^ 2 / 2)^d else 0) +
              (if x ∈ S then 1/(S.card : ℝ) else 0)) := by
      apply sum_le_sum
      intro x _
      unfold code
      split_ifs <;> simp [le_add_iff_nonneg_right]
    _ = (∑ x ∈ F, (w.corr b x ^ 2 / 2)^d) + 1 := by
      rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_ite_mem,univ_inter,sum_const,
          nsmul_eq_mul,mul_one_div,div_self hr.ne']
    _ ≤ _ := by
      have hc : (F.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hFS
      linarith [w.corr_power hb ht F hδ hsep hd,
        mul_le_mul_of_nonneg_right hc (pow_nonneg hδ d)]

private theorem code_bound {F S : Finset A} (d : ℕ) {b : A → ℝ} {x : A}
    (hx : x ∈ S) (hb : ∀ z, 0 ≤ b z) (ht : ∑ z, b z ≤ 1)
    (hp : ∀ s, 0 < w s → 0 < b (x+s)) :
    -log (w.code F S d b x) ≤
      (d : ℝ) * w.E (fun s => log (w s) - log (b (x+s))) + d +
      (if x ∈ S \ F then log (S.card : ℝ) else 0) := by
  by_cases hF : x ∈ F
  · have hc := w.corr_pos b x hp
    have hnot : x ∉ S \ F := fun h => (mem_sdiff.mp h).2 hF
    rw [code,ite_eq_left hF,ite_eq_right hnot,log_pow,
      log_div (pow_pos hc 2).ne' two_ne_zero,log_pow]
    have hh := mul_le_mul_of_nonneg_left (w.corr_kl b x hp) (Nat.cast_nonneg (α := ℝ) d)
    have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg (α := ℝ) d)
    norm_num
    linarith
  · have hk := w.kl_nonneg (fun s => b (x+s)) (fun _ => hb _) hp
      (by rw [sum_shift]; exact ht)
    rw [code,ite_eq_right hF,ite_eq_left hx,ite_eq_left (mem_sdiff.mpr ⟨hx,hF⟩),
      one_div,log_inv,neg_neg]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (by positivity) hk) (by positivity))

/-- Denoising inequality with a fixed additive error. -/
theorem denoise (q : A → A → ℝ) (h₀ : ∀ z a, 0 ≤ q z a)
    (h₁ : ∀ z, ∑ a, q z a ≤ 1)
    (h₂ : ∀ x y s, 0 < p x → 0 < u y → 0 < w s → 0 < q (x+y) (x+s))
    {S F : Finset A} (hs : ∀ x, 0 < p x → x ∈ S) (hFS : F ⊆ S)
    {δ : ℝ} {d : ℕ} (hδ : 0 ≤ δ) (hsmall : S.card * δ^d ≤ 1) (hd : 1 ≤ d)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → w.affinity (y-x) ≤ δ)
    (hbad : (∑ x ∈ S \ F, p x) * log (S.card : ℝ) ≤ 1) :
    p.H + u.H - (p ⊛ u).H ≤ (d : ℝ) * risk p u w q + d + 4 := by
  obtain ⟨x,hx⟩ := p.exists_pos
  have hr : 0 < (S.card : ℝ) :=
    by exact_mod_cast card_pos.mpr ⟨x,hs x hx⟩
  let β := fun z => w.code F S d (q z)
  have h := cond_code p u β (fun _ _ => w.code_nn _ _ _ _ _)
    (fun z => w.code_total hr hFS hδ hsmall hd hsep (h₀ z) (h₁ z))
    (fun x y hx hy => w.code_pos (hs x hx) (fun s => h₂ x y s hx hy))
  have he : p.E (fun x => u.E (fun y => -log (β (x+y) x))) ≤
      p.E (fun x => u.E (fun y =>
        (d : ℝ) * w.E (fun s => log (w s) - log (q (x+y) (x+s))) + d +
        (if x ∈ S \ F then log (S.card : ℝ) else 0))) :=
    p.E_mono fun x hx => u.E_mono fun y hy =>
      w.code_bound d (hs x hx) (h₀ (x+y)) (h₁ (x+y)) (fun s => h₂ x y s hx hy)
  simp only [E_add,E_mul_left,E_const] at he
  have hbad' : p.E (fun x => if x ∈ S \ F then log (S.card : ℝ) else 0) ≤ 1 := by
    simp only [E,mul_ite,mul_zero,sum_ite_mem,univ_inter,← sum_mul]
    exact hbad
  unfold risk
  linarith

end LogRank.Entropy.Law
