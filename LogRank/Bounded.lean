module

public import LogRank.Branch
public import LogRank.Norm

/-!
# A constant branch for bounded Fourier norm

For a nonzero frequency, subtract any constant before estimating the
Fourier coefficient. Subtracting the endpoint in the direction of the
mean gives both a discrete lower bound on the distance from constancy
and an increment by the whole coefficient magnitude on a suitable fiber.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical ComplexConjugate

namespace LogRank
namespace Bounded

variable {G : Type} [AddCommGroup G] [Fintype G]

def mean (f : G → Bool) : ℝ := (∑ x, sign (f x)) / Fintype.card G

def gap (f : G → Bool) : ℝ := 1 - |mean f|

theorem mean_coeff (f : G → Bool) : (mean f : ℂ) = coeff f 0 := by
  simp [mean, coeff]

theorem mean_sum (f : G → Bool) :
    ∑ x, sign (f x) = mean f * Fintype.card G := by
  unfold mean
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Estimating a nontrivial coefficient by the distance to a signed endpoint. -/
theorem endpoint {s : AddChar G ℂ} (hs : s ≠ 0) (z : G → ℝ)
    {M μ : ℝ} (hb : ∀ x, |z x| ≤ M) (hm : ∑ x, z x = μ * Fintype.card G)
    {u : ℂ} (hu : ∑ x, (z x : ℂ) * conj (s x) = u * Fintype.card G) :
    ‖u‖ ≤ M - |μ| := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∑ x, |z x - a| = (M - |μ|) * Fintype.card G := by
    rcases le_or_gt 0 μ with hp | hn
    · refine ⟨M, ?_⟩
      have he (x) : |z x - M| = M - z x :=
        (abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (hb x)).2)).trans (neg_sub _ _)
      simp only [he, abs_of_nonneg hp, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hm]
      ring
    · refine ⟨-M, ?_⟩
      have he (x) : |z x - -M| = z x - -M := abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (hb x)).1)
      simp only [he, abs_of_neg hn, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hm]
      ring
  have hsum : ∑ x, ((z x - a : ℝ) : ℂ) * conj (s x) = u * Fintype.card G := by
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, hu, ← mul_sum, ← map_sum,
      AddChar.sum_eq_zero_iff_ne_zero.mpr hs, map_zero, mul_zero, sub_zero]
  have h := norm_sum_le univ (fun x ↦ ((z x - a : ℝ) : ℂ) * conj (s x))
  rw [hsum] at h
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_conj, AddChar.norm_apply, mul_one, ha] at h
  exact le_of_mul_le_mul_right h (Nat.cast_pos.mpr Fintype.card_pos)

theorem coeff_le_gap (f : G → Bool) {s : AddChar G ℂ} (hs : s ≠ 0) :
    ‖coeff f s‖ ≤ gap f := by
  apply endpoint hs (fun x ↦ sign (f x)) (fun x ↦ (abs_sign _).le) (mean_sum f)
  rw [coeff, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Taking conditional means on a subgroup preserves every coefficient
of a character trivial on that subgroup. -/
theorem sum_slice_mean (f : G → Bool) (H : AddSubgroup G) {s : AddChar G ℂ}
    (hs : res H s = 0) :
    ∑ x, (mean (slice f H x) : ℂ) * conj (s x) = coeff f s * Fintype.card G := by
  simp_rw [mean_coeff, coeff_slice, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, char_orthogonal]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_filter, hs, and_true, mem_support]
  split_ifs with h
  · rfl
  · rw [not_ne_iff.mp h, zero_mul]

theorem slice_mean_avg (f : G → Bool) (H : AddSubgroup G) :
    ∑ x, mean (slice f H x) = mean f * Fintype.card G := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, mean_coeff]
  simpa using sum_slice_mean f H (map_zero (res H))

theorem mean_increment (f : G → Bool) {s : AddChar G ℂ} (hs : s ≠ 0) :
    ∃ a : G, gap (slice f (ann {s}) a) ≤ gap f - ‖coeff f s‖ := by
  let H := ann {s}
  have ht : res H s = 0 := by
    ext x : 1
    exact x.property s (mem_singleton_self s)
  obtain ⟨a, _, ha⟩ := univ.exists_max_image (fun x ↦ |mean (slice f H x)|) univ_nonempty
  have h := endpoint hs (fun x ↦ mean (slice f H x)) (fun x ↦ ha x (mem_univ _))
    (slice_mean_avg f H) (sum_slice_mean f H ht)
  refine ⟨a, ?_⟩
  change gap (slice f H a) ≤ _
  unfold gap
  linarith

def active (f : G → Bool) : Finset (AddChar G ℂ) := (support f).erase 0

theorem nonempty_active {f : G → Bool} (hn : ¬ ∀ x, f x = f 0) : (active f).Nonempty := by
  by_contra h
  apply hn
  intro x
  apply sign_injective
  apply Complex.ofReal_injective
  rw [fourier_inversion, fourier_inversion f 0]
  apply sum_congr rfl
  intro s hs
  have he : s = 0 := by
    by_contra hs'
    exact h ⟨s, mem_erase.mpr ⟨hs', hs⟩⟩
  simp [he]

theorem parseval_active (f : G → Bool) :
    (∑ s ∈ active f, ‖coeff f s‖^2) = (1 + |mean f|) * gap f := by
  have he : active f = (univ.erase (0 : AddChar G ℂ)).filter (fun s ↦ coeff f s ≠ 0) := by
    ext s
    simp [active]
  rw [he, sum_filter_of_ne (fun s _ h ↦ by
    intro hs
    simp [hs] at h)]
  have h := sum_erase_add univ (fun s ↦ ‖coeff f s‖^2) (mem_univ 0)
  rw [parseval, ← mean_coeff, Complex.norm_real, Real.norm_eq_abs] at h
  unfold gap
  linarith

theorem gap_pos {f : G → Bool} (hn : ¬ ∀ x, f x = f 0) : 0 < gap f := by
  obtain ⟨s, hs⟩ := nonempty_active hn
  obtain ⟨hs0, hsf⟩ := mem_erase.mp hs
  exact (norm_pos_iff.mpr (mem_support.mp hsf)).trans_le (coeff_le_gap f hs0)

theorem gap_le_energy {f : G → Bool} (hn : ¬ ∀ x, f x = f 0) :
    gap f ≤ ∑ s ∈ active f, ‖coeff f s‖^2 := by
  rw [parseval_active]
  linarith [mul_nonneg (abs_nonneg (mean f)) (gap_pos hn).le]

/-- A nonconstant sign stays a definite distance from either signed endpoint. -/
theorem sparsity_gap {f : G → Bool} (hn : ¬ ∀ x, f x = f 0) :
    1 ≤ (sparsity f : ℝ) * gap f := by
  apply le_of_mul_le_mul_right _ (gap_pos hn)
  rw [one_mul, mul_assoc, ← sq]
  calc
    _ ≤ ∑ s ∈ active f, ‖coeff f s‖^2 := gap_le_energy hn
    _ ≤ ∑ _s ∈ active f, gap f ^ 2 := by
      exact sum_le_sum fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
        (coeff_le_gap f (mem_erase.mp hs).1) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (sq_nonneg _)

theorem exists_large {f : G → Bool} (hn : ¬ ∀ x, f x = f 0) :
    ∃ s ∈ support f, s ≠ 0 ∧ gap f ≤ spectralNorm f * ‖coeff f s‖ := by
  obtain ⟨s, hs, hmax⟩ := (active f).exists_max_image (fun t ↦ ‖coeff f t‖) (nonempty_active hn)
  obtain ⟨hs0, hsf⟩ := mem_erase.mp hs
  refine ⟨s, hsf, hs0, ?_⟩
  calc
    _ ≤ ∑ t ∈ active f, ‖coeff f t‖^2 := gap_le_energy hn
    _ ≤ ∑ t ∈ active f, ‖coeff f t‖ * ‖coeff f s‖ := by
      apply sum_le_sum
      intro t ht
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hmax t ht) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, spectralNorm_eq]
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ ↦ norm_nonneg _))
        (norm_nonneg _)

theorem log_drop {x y C R : ℝ} (hx : 0 < x) (hy : 0 < y) (hR : 0 < R)
    (hC : 1 ≤ C) (h : C*y ≤ C*x - x) :
    C * Real.log (R*y) + 1 ≤ C * Real.log (R*x) := by
  have hg := mul_le_mul_of_nonneg_left (log_gap (mul_pos hR hx) (mul_pos hR hy))
    (show 0 ≤ C by linarith)
  rw [mul_div_mul_left _ _ hR.ne', mul_sub, mul_one, ← mul_div_assoc] at hg
  have hq : C*y/x ≤ C - 1 := (div_le_iff₀ hx).mpr (by linarith)
  linarith

theorem branch_aux {C : ℝ} (hC : 1 ≤ C) (R n : ℕ) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (Q : AddChar G ℂ → Prop) (f : G → Bool),
      Covers Q f → spectralNorm f ≤ C → sparsity f ≤ R →
      ((¬ ∀ x, f x = f 0) → C * Real.log ((R : ℝ) * gap f) < n) →
      ConstantBranch Q f n := by
  induction n with
  | zero =>
    intro G _ _ Q f _ _ hr hlog
    apply ConstantBranch.of_constant (by simp)
    by_contra hn
    have hg := (sparsity_gap hn).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (gap_pos hn).le)
    have hlo := mul_nonneg (show 0 ≤ C by linarith) (Real.log_nonneg hg)
    have hhi := hlog hn
    rw [Nat.cast_zero] at hhi
    exact (not_lt_of_ge hlo) hhi
  | succ n ih =>
    intro G _ _ Q f hQ hf hr hlog
    by_cases hn : ∀ x, f x = f 0
    · exact .of_constant (by positivity) hn
    obtain ⟨s, hs, hs0, hlarge⟩ := exists_large hn
    obtain ⟨a, ha⟩ := mean_increment f hs0
    let H := ann {s}
    let g := slice f H a
    have hlog' (hn' : ¬ ∀ x, g x = g 0) : C * Real.log ((R : ℝ) * gap g) < n := by
      have hd : C * gap g ≤ C * gap f - gap f := by
        have hs' := hlarge.trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
        have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ C by linarith)
        change C * gap g ≤ _ at hm
        linarith
      have hR : (0 : ℝ) < R := Nat.cast_pos.mpr ((sparsity_pos f).trans_le hr)
      have hstep := log_drop (gap_pos hn) (gap_pos hn') hR hC hd
      have hlo := hlog hn
      rw [Nat.cast_succ] at hlo
      linarith
    have hg := ih H (induced Q H) g (hQ.slice H a) ((spectralNorm_slice_le f H a).trans hf)
      ((sparsity_slice_le f H a).trans hr) hlog'
    have hB : ∀ q ∈ ({s} : Finset (AddChar G ℂ)), Q q := by simpa using hQ.1 s hs
    have h := ConstantBranch.prepend (f := f) {s} hB a hg
    simpa only [card_singleton, Nat.cast_succ, Nat.cast_zero, zero_add, add_comm (1 : ℝ)] using h

end Bounded

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : AddChar G ℂ → Prop}
  {f : G → Bool} {C : ℝ}

/-- A branch requiring at most `⌊C log r⌋ + 1` queries. -/
theorem bounded_branch_floor (hQ : Covers Q f) (hC : 1 ≤ C) (hf : spectralNorm f ≤ C) :
    ConstantBranch Q f (⌊C * Real.log (sparsity f : ℝ)⌋₊ + 1 : ℕ) := by
  apply Bounded.branch_aux hC (sparsity f) _ G Q f hQ hf le_rfl
  intro hn
  have hr : 0 < (sparsity f : ℝ) := Nat.cast_pos.mpr (sparsity_pos f)
  have hgap : Bounded.gap f ≤ 1 := sub_le_self _ (abs_nonneg _)
  have hlog := Real.log_le_log (mul_pos hr (Bounded.gap_pos hn))
    (mul_le_of_le_one_right hr.le hgap)
  rw [Nat.cast_succ]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog (by linarith)) (Nat.lt_floor_add_one _)

/-- Uniform form used by the subpolynomial recursion. -/
theorem bounded_branch (hQ : Covers Q f) (hC : 1 ≤ C) (hf : spectralNorm f ≤ C) :
    ConstantBranch Q f (20 * C * Real.log (2 * (sparsity f : ℝ))) := by
  apply (bounded_branch_floor hQ hC hf).mono
  have hr : 1 ≤ (sparsity f : ℝ) := Nat.one_le_cast.mpr (sparsity_pos f)
  have hC0 : 0 ≤ C := by linarith
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith : 0 < (sparsity f : ℝ))
      (show (sparsity f : ℝ) ≤ 2 * sparsity f by linarith)) hC0
  have hmin := mul_le_mul_of_nonneg_left (log_size_lower (sparsity_pos f)) hC0
  have hlo := Nat.floor_le (mul_nonneg hC0 (Real.log_nonneg hr))
  rw [Nat.cast_succ]
  linarith

end LogRank
