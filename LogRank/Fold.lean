module
public import LogRank.Cancellation
public import LogRank.Branch

/-!
# Dropping the Fourier norm by a batch of queries

We use sums over all offsets. In each fiber the average squared norm is
exactly the sum of the squared magnitudes. Applying 2uv ≤ u² + v² with
u the total mass of the fiber avoids square roots and the zero-fiber case.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace LogRank
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma offset_second_moment (c : AddChar G ℂ → ℂ) (D : Finset (AddChar G ℂ)) :
    (∑ a : G, ‖∑ s ∈ D, c s * s a‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ s ∈ D, ‖c s‖ ^ 2 := by
  have he (a : G) : ((‖∑ s ∈ D, c s * s a‖ ^ 2 : ℝ) : ℂ) =
      ∑ s ∈ D, ∑ t ∈ D, (c s * conj (c t)) * (s a * conj (t a)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by rw [map_mul]; ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, char_orthogonal]
  rw [sum_eq_single_of_mem s hs]
  · rw [ite_eq_left rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, Complex.ofReal_natCast]
  · intro t _ ht
    rw [ite_eq_right (Ne.symm ht), mul_zero]

private lemma offset_first_moment (f : G → Bool) (D : Finset (AddChar G ℂ))
    (s : AddChar G ℂ) (hs : s ∈ D) (hc : coeff f s ≠ 0)
    (hmax : ∀ t ∈ D, ‖coeff f t‖ ≤ ‖coeff f s‖) :
    2 * (∑ a : G, ‖∑ t ∈ D, coeff f t * t a‖) ≤
      (Fintype.card G : ℝ) * ((∑ t ∈ D, ‖coeff f t‖) + ‖coeff f s‖) := by
  let M := ∑ t ∈ D, ‖coeff f t‖
  let m := ‖coeff f s‖
  let Z (a : G) := ‖∑ t ∈ D, coeff f t * t a‖
  have hp : 0 < M := (norm_pos_iff.mpr hc).trans_le
    (single_le_sum (f := fun t => ‖coeff f t‖) (fun t _ => norm_nonneg _) hs)
  have hh : ∑ t ∈ D, ‖coeff f t‖ ^ 2 ≤ M * m := by
    unfold M m
    rw [sum_mul]
    exact sum_le_sum fun t ht => by rw [sq]; gcongr; exact hmax t ht
  have hd (a : G) : 2 * M * Z a ≤ Z a ^ 2 + M ^ 2 := by nlinarith [sq_nonneg (Z a - M)]
  have h := sum_le_sum (s := univ) fun a _ => hd a
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  have he : ∑ a, Z a ^ 2 = (Fintype.card G : ℝ) * ∑ t ∈ D, ‖coeff f t‖ ^ 2 :=
    offset_second_moment _ _
  rw [he] at h
  apply le_of_mul_le_mul_left _ hp
  change M * (2 * ∑ a, Z a) ≤ M * ((Fintype.card G : ℝ) * (M + m))
  linarith only [h, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

lemma fold_estimate (f : G → Bool) (B : Finset (AddChar G ℂ)) :
    ∃ F : Finset (AddChar G ℂ), F ⊆ support f ∧
      (∀ s ∈ F, ∀ t ∈ F, s - t ∈ AddSubgroup.closure (B : Set (AddChar G ℂ)) → s = t) ∧
      ∃ a : G, 2 * spectralNorm (slice f (ann B) a) + (∑ s ∈ support f \ F, ‖coeff f s‖) ≤
        2 * spectralNorm f := by
  let H := ann B
  let T := (support f).image (res H)
  let D (t : AddChar H ℂ) := (support f).filter fun s => res H s = t
  have hh (t : AddChar H ℂ) : ∃ s, t ∈ T → s ∈ D t ∧
      ∀ u ∈ D t, ‖coeff f u‖ ≤ ‖coeff f s‖ := by
    by_cases ht : t ∈ T
    · obtain ⟨s, hs⟩ := (D t).exists_max_image (fun u => ‖coeff f u‖)
        (filter_nonempty_iff.mpr (mem_image.mp ht))
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose pick hp using hh
  have hp₁ (t) (ht : t ∈ T) : pick t ∈ support f ∧ res H (pick t) = t :=
    mem_filter.mp (hp t ht).1
  have hinj : Set.InjOn pick T := by
    intro s hs t ht he
    exact ((hp₁ s hs).2.symm.trans (congrArg (res H) he)).trans (hp₁ t ht).2
  have hF : T.image pick ⊆ support f :=
    image_subset_iff.mpr fun t ht => (hp₁ t ht).1
  refine ⟨T.image pick, hF, ?_, ?_⟩
  · intro s hs t ht h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    exact congrArg pick (((hp₁ u hu).2.symm.trans (res_eq_of_sub_mem h)).trans (hp₁ v hv).2)
  have hsum (t) (ht : t ∈ T) :
      2 * (∑ a : G, ‖coeff (slice f H a) t‖) ≤
      (Fintype.card G : ℝ) * ((∑ s ∈ D t, ‖coeff f s‖) + ‖coeff f (pick t)‖) := by
    simp_rw [coeff_slice]
    exact offset_first_moment f (D t) (pick t) (hp t ht).1
      (mem_support.mp (hp₁ t ht).1) (hp t ht).2
  have htot := sum_le_sum hsum
  have hfull (a : G) : (∑ t ∈ T, ‖coeff (slice f H a) t‖) = spectralNorm (slice f H a) := by
    rw [spectralNorm_eq]
    exact (sum_subset (support_slice f H a) (fun t _ ht => by
      simp only [mem_support, ne_eq, not_not] at ht
      rw [ht, norm_zero])).symm
  have hsel : (∑ t ∈ T, ‖coeff f (pick t)‖) = ∑ s ∈ T.image pick, ‖coeff f s‖ :=
    by rw [sum_image hinj]
  have hmass : (∑ t ∈ T, ∑ s ∈ D t, ‖coeff f s‖) = spectralNorm f := by
    rw [spectralNorm_eq]
    exact sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem (res H) hs) _
  rw [← mul_sum, ← mul_sum, sum_add_distrib, hmass, hsel, sum_comm] at htot
  simp_rw [hfull] at htot
  have hs := sum_sdiff (f := fun s => ‖coeff f s‖) hF
  rw [← spectralNorm_eq] at hs
  by_contra! hbad
  have hb (a : G) (_ : a ∈ univ) :
      spectralNorm f + (∑ s ∈ T.image pick, ‖coeff f s‖) <
        2 * spectralNorm (slice f H a) := by
    change ∀ a, 2 * spectralNorm f < 2 * spectralNorm (slice f H a) + _ at hbad
    linarith [hbad a]
  have hs' := sum_lt_sum_of_nonempty univ_nonempty hb
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hs'
  exact (not_lt_of_ge htot) hs'

lemma fold_drop {f : G → Bool} {Q : AddChar G ℂ → Prop} {K : ℝ}
    (hQ : Covers Q f) (hK : 0 < K)
    (h : ¬ NoFold (fun s => ‖scaled f s‖) (support f) K) :
    ∃ B : Finset (AddChar G ℂ), (∀ q ∈ B, Q q) ∧ 0 < B.card ∧
    ∃ a, (B.card : ℝ) + 2 * K * Real.log (spectralNorm (slice f (ann B) a)) ≤
      2 * K * Real.log (spectralNorm f) := by
  unfold NoFold at h
  push Not at h
  obtain ⟨B, hB, hn⟩ := h
  have hpos : 0 < B.card := by
    by_contra! hp
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hp)
    subst B
    have hh := hn (support f) (by rfl) (by simp [sub_eq_zero])
    simp at hh
  have hq (q) (hq : q ∈ B) : Q q := by
    obtain ⟨s, hs, t, ht, rfl⟩ := hB q hq
    exact hQ.2 _ hs _ ht
  obtain ⟨F, hF, hsep, a, hcost⟩ := fold_estimate f B
  have hbad := hn F hF hsep
  simp_rw [norm_scaled] at hbad
  rw [← sum_div] at hbad
  refine ⟨B, hq, hpos, a, ?_⟩
  have hx := zero_lt_one.trans_le (spectralNorm_one_le f)
  have hy := zero_lt_one.trans_le (spectralNorm_one_le (slice f (ann B) a))
  have hgap := log_gap hx hy
  have hd : (B.card : ℝ) / K ≤ 2 * (1 - spectralNorm (slice f (ann B) a) / spectralNorm f) := by
    refine hbad.le.trans ?_
    rw [mul_sub, mul_one, ← mul_div_assoc, le_sub_iff_add_le, ← add_div, div_le_iff₀ hx]
    linarith
  have hc := (div_le_iff₀ hK).mp (hd.trans (mul_le_mul_of_nonneg_left hgap (by norm_num)))
  linarith

end LogRank
