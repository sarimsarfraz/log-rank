module
public import LogRank.DegreeSpec
public import LogRank.Composition.Budget
public import LogRank.LocalProfile

/-! The local degree condition, allowing all alternating factors. -/
@[expose] public section
noncomputable section
namespace LogRank.Degree
open GroupEntropy AltChart Layers LinearNormalizer Chief Charts Real
open scoped Classical Matrix

variable {G H S ι : Type} [Group G] [Group H] [Group S] [Fintype ι] [DecidableEq ι]
  {r : ℕ} {B : ℝ}

lemma quadratic_bound {d : ℕ} (hr : 0 < r) (hd : 0 < d) (h : d ≤ r^2) :
    10^6 * log (2*(d:ℝ))^2 ≤ (L r)^40 := by
  have hL : 0 ≤ log (2*(d:ℝ)) := by linarith only [TwoThirds.half_le_log hd]
  have hh : log (2*(d:ℝ)) ≤ 2 * L r := by
    have hm : 2*(d:ℝ) ≤ (2*(r:ℝ))^2 := by
      have h' : (d:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast h
      nlinarith only [h',sq_nonneg (r:ℝ)]
    have hl := log_le_log (by positivity) hm
    rw [log_pow] at hl
    unfold L
    push_cast at hl
    linarith
  calc
    _ ≤ 10^6 * (2 * L r)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hh _) (by norm_num)
    _ = 4000000 * (L r)^2 := by ring
    _ ≤ (L r)^38 * (L r)^2 := mul_le_mul_of_nonneg_right
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (one_half hr) 38)) (sq_nonneg _)
    _ = _ := (pow_add _ 38 2).symm

lemma test (h : QuadraticOrAlt S) (hr : 0 < r) : DegreeTest r S := by
  refine h.imp_right fun hs => ?_
  intro ι _ _ _ hd ρ hi hu
  exact (hs ι ρ hi hu).trans (quadratic_bound hr Fintype.card_pos hd)

lemma condition [Finite G] (h : OnFactors G (DegreeTest r)) (hr : 0 < r) :
    LocalProfile.Condition G r ((L r)^40) := by
  intro U hu S _ _ hn p hp δ _ _ _ V hv hd
  have : Finite S := Finite.of_surjective _ hp
  rcases h U hu S hn p hp with ⟨m,⟨e⟩⟩|hs
  · rcases le_or_gt 7 m with hm|hm
    · exact Or.inr ⟨m,hm,⟨e⟩⟩
    have hb : (6:ℝ)^2 ≤ (L r)^40 := le_trans (by norm_num) (Composition.threshold_large hr)
    exact Or.inl ((small_alt (show m ≤ 6 by omega) hb).of_injective e.toMonoidHom e.injective)
  exact Or.inl (Sections.Small.of_order (hs δ hd V.mat hv V.inv))

lemma factors (h : OnFactors G QuadraticOrAlt) (hr : 0 < r) : OnFactors G (DegreeTest r) :=
  fun U hu S _ _ hn p hp => test (h U hu S hn p hp) hr

end LogRank.Degree
