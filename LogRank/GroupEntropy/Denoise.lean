module

public import LogRank.GroupEntropy.Affinity

/-!
# Conditional entropy from a noisy forecast

Construct a code on each observation fiber directly, without normalizing the
conditional input distribution. The labels outside the separated set
are assigned the cost of a uniform code. For the rest, the affinity
estimate bounds the coding cost by the relative entropy of the forecast.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A : Type} [Fintype A] (W : A → Law A)

private def code (F S : Finset A) (d : ℕ) (b : A → ℝ) (x : A) : ℝ :=
  if x ∈ F then (corr (W x) b ^ 2 / 2)^d else if x ∈ S then 1/(S.card:ℝ) else 0

private theorem code_nn (F S : Finset A) (d : ℕ) (b : A → ℝ) (x : A) :
    0 ≤ code W F S d b x := by
  unfold code
  split_ifs <;> positivity

private theorem code_pos {F S : Finset A} {d : ℕ} {b : A → ℝ} {x : A}
    (hx : x ∈ S) (hb : ∀ s, 0 < W x s → 0 < b s) :
    0 < code W F S d b x := by
  have hr : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have hc := corr_pos (W x) b hb
  unfold code
  rw [ite_eq_left hx]
  split <;> positivity

private theorem code_total {F S : Finset A} {d : ℕ} {b : A → ℝ} {δ : ℝ}
    (hr : 0 < (S.card : ℝ)) (hFS : F ⊆ S)
    (hδ : 0 ≤ δ) (hsmall : S.card * δ^d ≤ 1) (hd : 1 ≤ d)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → aff (W x) (W y) ≤ δ)
    (hb : ∀ z, 0 ≤ b z) (ht : ∑ z, b z ≤ 1) :
    ∑ x, code W F S d b x ≤ 4 := by
  calc
    _ ≤ ∑ x, ((if x ∈ F then (corr (W x) b ^ 2 / 2)^d else 0) +
              (if x ∈ S then 1/(S.card : ℝ) else 0)) := by
      apply sum_le_sum
      intro x _
      unfold code
      split_ifs <;> simp [le_add_iff_nonneg_right]
    _ = (∑ x ∈ F, (corr (W x) b ^ 2 / 2)^d) + 1 := by
      rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_ite_mem,univ_inter,sum_const,
          nsmul_eq_mul,mul_one_div,div_self hr.ne']
    _ ≤ _ := by
      have hc : (F.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hFS
      linarith [corr_power W hb ht F hδ hsep hd,
        mul_le_mul_of_nonneg_right hc (pow_nonneg hδ d)]

private theorem cost_bound {F S : Finset A} (d : ℕ) {b : A → ℝ} {x : A}
    (hx : x ∈ S) (hb : ∀ z, 0 ≤ b z) (ht : ∑ z, b z ≤ 1)
    (hp : ∀ s, 0 < W x s → 0 < b s) :
    -log (code W F S d b x) ≤
      (d : ℝ) * (W x).E (fun s => log (W x s) - log (b s)) + d +
      (if x ∈ S \ F then log (S.card : ℝ) else 0) := by
  by_cases hF : x ∈ F
  · have hc := corr_pos (W x) b hp
    have hnot : x ∉ S \ F := fun h => (mem_sdiff.mp h).2 hF
    rw [code,ite_eq_left hF,ite_eq_right hnot,log_pow,
      log_div (pow_pos hc 2).ne' two_ne_zero,log_pow]
    have hh := mul_le_mul_of_nonneg_left (corr_kl (W x) b hp) (Nat.cast_nonneg (α := ℝ) d)
    have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg (α := ℝ) d)
    norm_num
    linarith
  · have hk := (W x).kl_nonneg b hb hp ht
    rw [code,ite_eq_right hF,ite_eq_left hx,ite_eq_left (mem_sdiff.mpr ⟨hx,hF⟩),
      one_div,log_inv,neg_neg]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (by positivity) hk) (by positivity))

/-- Denoising inequality with a fixed additive error. -/
theorem denoise {B Θ : Type} [Fintype B] (p : Law A) (u : Law B) (Z : A → B → Θ)
    (q : Θ → A → ℝ) (h₀ : ∀ z a, 0 ≤ q z a)
    (h₁ : ∀ z, ∑ a, q z a ≤ 1)
    (h₂ : ∀ x y s, 0 < p x → 0 < u y → 0 < W x s → 0 < q (Z x y) s)
    {S F : Finset A} (hs : ∀ x, 0 < p x → x ∈ S) (hFS : F ⊆ S)
    {δ : ℝ} {d : ℕ} (hδ : 0 ≤ δ) (hsmall : S.card * δ^d ≤ 1) (hd : 1 ≤ d)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → aff (W x) (W y) ≤ δ)
    (hbad : (∑ x ∈ S \ F, p x) * log (S.card : ℝ) ≤ 1) :
    condH p u Z ≤ (d : ℝ) *
      p.E (fun x => u.E (fun y => risk (W x) (q (Z x y)))) + d + 4 := by
  obtain ⟨x,hx⟩ := p.exists_pos
  have hr : 0 < (S.card : ℝ) :=
    by exact_mod_cast card_pos.mpr ⟨x,hs x hx⟩
  let β := fun z => code W F S d (q z)
  have h := code_bound p u Z β 4 (fun _ _ => code_nn W _ _ _ _ _)
    (fun x y hx hy => code_pos W (hs x hx) (fun s => h₂ x y s hx hy))
    (fun z => code_total W hr hFS hδ hsmall hd hsep (h₀ z) (h₁ z))
  have he : p.E (fun x => u.E (fun y => -log (β (Z x y) x))) ≤
      p.E (fun x => u.E (fun y =>
        (d : ℝ) * (W x).E (fun s => log (W x s) - log (q (Z x y) s)) + d +
        (if x ∈ S \ F then log (S.card : ℝ) else 0))) :=
    p.E_mono fun x hx => u.E_mono fun y hy =>
      cost_bound W d (hs x hx) (h₀ (Z x y)) (h₁ (Z x y)) (fun s => h₂ x y s hx hy)
  simp only [E_add,E_mul_left,E_const] at he
  have hbad' : p.E (fun x => if x ∈ S \ F then log (S.card : ℝ) else 0) ≤ 1 := by
    simp only [E,mul_ite,mul_zero,sum_ite_mem,univ_inter,← sum_mul]
    exact hbad
  unfold risk
  linarith

end LogRank.GroupEntropy
