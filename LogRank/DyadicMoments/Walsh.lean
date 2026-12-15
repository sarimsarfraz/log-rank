module
public import LogRank.DyadicMoments.Planes
public import LogRank.DyadicPrice.Alternative

/-! A lower bound on all even convolution moments of a nonconstant sign after centering. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {f : G → Bool} {r m : ℕ}

lemma constant_of_zero (hf : ∀ a, 0 < spectrum f a → a = 0) (x : G) :
    f x = f 0 := by
  have hs (a : AddChar G ℂ) (ha : a ∈ support f) : a = 0 := by
    let b : freq f := ⟨a,mem_freq ha⟩
    have hb := hf b ((spectrum_pos_iff f b).mpr ha)
    exact congrArg Subtype.val hb
  apply sign_injective
  apply Complex.ofReal_injective
  rw [fourier_inversion,fourier_inversion]
  refine sum_congr rfl (fun a ha => ?_)
  rw [hs a ha]
  simp

lemma mass_nonzero (hf : ¬∀ x, f x = f 0) :
    ∃ a : freq f, 0 < spectrum f a ∧ a ≠ 0 := by
  by_contra! h
  exact hf (constant_of_zero h)

lemma lower (hb : ∀ x : G, x+x=0) (hs : sparsity f ≤ r) (hf : ¬∀ x, f x = f 0)
    (hm : Even m) :
    1/(2*(r:ℝ))^2/4 ≤ power (cut (walsh f)) m 0 := by
  have hc (h : freq f) :
      (∑ a, walsh f a * walsh f (h-a)) = unit h := by
    rw [walsh_square hb]
    by_cases hh : h = 0 <;> simp [unit,hh]
  have hz : (walsh f 0)^2 ≤ 1 := by rw [walsh_sq hb]; exact (spectrum f).le_one _
  refine le_trans ?_ (even_lower hc hm hz)
  rw [walsh_sq hb]
  obtain ⟨a,ha,hneq⟩ := mass_nonzero hf
  have h := add_le_sum (s := univ) (f := fun a => spectrum f a)
    (fun _ _ => (spectrum f).nn _) (mem_univ a) (mem_univ 0) hneq
  rw [Law.total] at h
  exact div_le_div_of_nonneg_right ((spectrum_floor hb hs a ha).trans
    (le_sub_iff_add_le.mpr h)) (by norm_num)

end LogRank.Dyadic.Moments
