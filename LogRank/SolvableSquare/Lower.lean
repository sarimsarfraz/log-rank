module

public import LogRank.SolvableSquare.Lower.Retain
public import LogRank.Stretched.Lower

/-!
# Lower bound for the squarefree coefficient statistic

The short lists supply a lower bound for total coefficient magnitude.
Jensen's inequality and the squarefree coefficient theorem then give
the corresponding lower bound for the square statistic.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open MonoidRows Entropy.Law
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {I : Type} [Fintype I] [DecidableEq I]
  {η : Law (Key P)} {K L : ℝ} {d D : ℕ}
  {u : Key P → G → ℂ} {dec : Key P → Key P → Key P}


open Stretched (Scale small sets mem_sets)

namespace Lower

theorem mass_lower (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.ShortBound η K d)
    (hdec : ∀ j : I, (draw η I).prob
      (fun t => ¬ Usable η K (fun x => x ≠ bad) dec j t) ≤ K^(-(5:ℝ)))
    (hu : ∀ a, Coeff (charVal a) (u a))
    (hn : ∀ a, 0 < η a → size (u a) = 1) :
    exp (-2*(D:ℝ)^2) ≤ massMean η K D u dec I := by
  obtain ⟨j⟩ : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) h.n_two)
  obtain ⟨book,_,hc,hbook⟩ := candidate_list h hs hb j
  have hp := retained_probability book j h (hdec j) hu hbook
  have ht := (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1/2:ℝ)^D)).trans
    (retained_bound book j hu hn hc)
  apply le_of_mul_le_mul_left _ (exp_pos ((D:ℝ)^2/4))
  refine le_trans ?_ ht
  have hpow : exp (-(D:ℝ)) ≤ (1/2:ℝ)^D := by
    rw [exp_neg,one_div,inv_pow]
    refine (inv_le_inv₀ (exp_pos _) (by positivity)).mpr ?_
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    linarith only [mul_le_mul_of_nonneg_left Stretched.log_two_small (Nat.cast_nonneg D),
      Nat.cast_nonneg (α := ℝ) D]
  rw [← exp_add]
  have he : 4 * exp ((D:ℝ)^2/4 + -2*(D:ℝ)^2) ≤ exp (-(D:ℝ)) :=
    Stretched.absorb_exp (by linarith only [h.D2,h.dD,h.d1])
  linarith only [he,hpow]

theorem mean_sq_bound (hD : 1 ≤ D) :
    (massMean η K D u dec I)^2 ≤ exp (28*(D:ℝ)^2) * squareMean η K D u dec I := by
  unfold massMean squareMean
  refine ((η.samples I).sq_E_le _).trans ?_
  rw [← E_mul_left]
  refine E_mono _ fun X _ => ((uniform G).sq_E_le _).trans ?_
  rw [← E_mul_left]
  refine E_mono _ fun g _ => ((uniform (Noise I G)).sq_E_le _).trans ?_
  rw [← E_mul_left]
  refine E_mono _ fun ω _ => ?_
  refine (squarefree_coefficient_bound D hD I _ (poly η K D u dec X g ω)
    (fun s hs' => (mem_sets _).mp hs')).trans ?_
  exact mul_le_mul_of_nonneg_right (Stretched.degree_cost D)
    (sum_nonneg fun _ _ => norm_nonneg _)

end Lower

theorem square_lower (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.ShortBound η K d)
    (hdec : ∀ j : I, (draw η I).prob
      (fun t => ¬ Usable η K (fun x => x ≠ bad) dec j t) ≤ K^(-(5:ℝ)))
    (hu : ∀ a, Coeff (charVal a) (u a))
    (hn : ∀ a, 0 < η a → size (u a) = 1) :
    exp (-32*(D:ℝ)^2) ≤ squareMean η K D u dec I := by
  apply le_of_mul_le_mul_left _ (exp_pos (28*(D:ℝ)^2))
  rw [← exp_add,show 28*(D:ℝ)^2 + -32*(D:ℝ)^2 =
    -2*(D:ℝ)^2 + -2*(D:ℝ)^2 by ring,exp_add,← sq]
  exact (pow_le_pow_left₀ (exp_pos _).le (Lower.mass_lower h hs hb hdec hu hn) 2).trans
    (Lower.mean_sq_bound (Nat.one_le_cast.mp h.D1))

end LogRank.SolvableSquare
