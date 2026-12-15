module

public import LogRank.GroupParent.Bounds

/-! The finite statement used when maximizing the number of essential inputs. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank

/-- A normalized coupling of two tuples with equal sums and bounded product densities
cannot have an output requiring more essential coordinates than the list exponent.
The padding length and prediction threshold depend only on the displayed constants.
It is enough that the output be a function of the entire input tuple. -/
def GroupParentTheorem : Prop :=
  ∀ (D n : ℕ) (C : ℝ), 1 ≤ n → 1 ≤ C →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (A I M : Type) [Fintype A] [AddCommMonoid M] [Fintype I] [DecidableEq I],
    Fintype.card I = n → ∀ (key : A → M) (p : A → ℝ), IsLaw p →
    (∀ ν : A → ℝ, IsLaw ν → (∀ a, ν a ≤ C * p a) → KeyLists key ν N ((2 * N) ^ D) (1 / 16)) →
    ∀ μ : (I → A) → (I → A) → ℝ,
    (∀ x y, 0 ≤ μ x y) → (∑ x, ∑ y, μ x y) = 1 →
    (∀ x, ∑ y, μ x y ≤ C * iid p x) → (∀ y, ∑ x, μ x y ≤ C * iid p y) →
    (∀ x y, μ x y ≠ 0 → ∑ i, key (x i) = ∑ i, key (y i)) →
    ∀ (i₀ : I) (g : (I → A) → A) (J : Finset I),
    (∀ x y, μ x y ≠ 0 → g x = y i₀) →
    (∀ j ∈ J, ∀ h : (I → A) → A,
      (∀ x x', (∀ i, i ≠ j → x i = x' i) → h x = h x') →
      (∑ x, ∑ y, if h x = y i₀ then μ x y else 0) ≤ δ) →
    J.card ≤ D

open Parent GroupParent

private lemma key_exponent_le {M B : ℝ} {k n D : ℕ} (hM : 1 ≤ M)
    (hlarge : 4 * B * (2 * (n : ℝ)) ^ D < M)
    (hbound : M ^ k * (1 / 4) ≤ B * (2 * (M * n)) ^ D) : k ≤ D := by
  by_contra! h
  have hp := pow_le_pow_right₀ hM (show D + 1 ≤ k from h)
  have hp' := mul_lt_mul_of_pos_left hlarge
    (pow_pos (lt_of_lt_of_le zero_lt_one hM) D)
  rw [pow_succ] at hp
  rw [show 2 * (M * n) = M * (2 * n) by ring, mul_pow] at hbound
  linarith only [hp, hp', hbound]

/-- Random padding and deterministic decoding of the concealed positions. -/
theorem group_parent_theorem : GroupParentTheorem := by
  intro D n C hn hC
  let B := C * 2 ^ n
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max (16 * B ^ 2) (4 * B * (2 * (n : ℝ)) ^ D))
  obtain ⟨hm₁, hm₂⟩ := max_lt_iff.mp hm
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm₁
  let M := (m : ℝ) + 1
  have hM : 1 ≤ M := by unfold M; linarith
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlarge : 4 * B * (2 * (n : ℝ)) ^ D < M := by unfold M; linarith
  let δ : ℝ := (1 / 4) / M ^ n
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨(m + 1) * n, Nat.mul_pos (Nat.succ_pos m) hn, δ, hδ, ?_⟩
  intro A I T _ _ _ _ hi key p hp hlist μ hμ h1 hx hy hsum i g J hg hh
  have hjoint := law_joint hμ h1
  obtain ⟨ν, hν, hνp, hpν, hc⟩ := mix_filler hp (law_right hjoint) hC hy i
  have htab : Fintype.card (Option (Fin m)) * Fintype.card I = (m + 1) * n := by
    rw [Fintype.card_option, Fintype.card_fin, hi]
  have hrow : (Fintype.card (Option (Fin m)) : ℝ) = M := by
    simp [M]
  obtain ⟨L, hcard, hL⟩ := table_lists (hlist ν hν hνp) htab none i
  have hC0 := le_trans zero_le_one hC
  have hleft : ∀ x, left μ x ≤ B * iid ν x := by
    simpa only [hi, B, left] using mix_dom hp hpν hC0 hx
  have hright : ∀ y, right μ y ≤ B * iid ν y := by
    simpa only [hi, B, right] using mix_dom hp hpν hC0 hy
  have hmiss := coupled_miss hν hjoint hsum hB.le hright i hc hm0 hm₁.le L hL
  have hsize : (Fintype.card (Option (Fin m)) : ℝ) ^ J.card * δ ≤ 1 / 4 := by
    have hj : J.card ≤ n := by rw [← hi]; exact card_le_univ _
    rw [hrow]
    calc
      _ ≤ M ^ n * δ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hj) hδ.le
      _ = _ := mul_div_cancel₀ _ (pow_pos hM0 n).ne'
  have hbound := positions_bound hν hjoint hB.le hleft i g hg J hδ.le hsize hh none L hcard hmiss
  rw [hrow] at hbound
  apply key_exponent_le hM hlarge
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, M] using hbound

end LogRank
