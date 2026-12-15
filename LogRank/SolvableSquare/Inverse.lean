module
public import LogRank.SolvableSquare.Input
public import LogRank.SolvableSquare.Upper
public import LogRank.SolvableSquare.Lower
public import LogRank.MonoidHeat.Short
public import LogRank.MonoidRows.Gap
public import LogRank.Solvable.InverseSpec

/-!
# Quantitative restriction principle for finite solvable groups

The hypothesis concerns all cheap subgroups and the mass of all
labels except a choice of inequivalent irreducible restrictions.
The conclusion follows by using the upper and lower estimates for
the very same polynomial and summing the normalized sign square.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open MonoidRows Real Table
open Stretched (Scale small)

variable {d D n r : ℕ} {K L : ℝ}

theorem compare (h : Scale d D n K L) {m : ℝ}
    (he : exp (-32*(D:ℝ)^2) ≤ m⁻¹^2 + (K^400)⁻¹ + 7*exp (-40*(D:ℝ)^2)) :
    m < exp (17*(D:ℝ)^2) := by
  by_contra! hm
  have hi := inv_anti₀ (exp_pos _) hm
  rw [← exp_neg] at hi
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr ((exp_pos _).le.trans hm)) hi 2
  rw [sq (exp _),← exp_add] at hp
  have hk : (K^400)⁻¹ ≤ exp (-40*(D:ℝ)^2) :=
    (inv_anti₀ h.Kpos (le_self_pow₀ h.hk (by decide : 400 ≠ 0))).trans (inverse_small h)
  have he' : exp (-40*(D:ℝ)^2) ≤ exp (-34*(D:ℝ)^2) :=
    exp_le_exp.mpr (by linarith only [sq_nonneg (D:ℝ)])
  have hl : 9 * exp (-34*(D:ℝ)^2) < exp (-32*(D:ℝ)^2) :=
    Stretched.absorb_exp_lt (by linarith only [h.dD,h.d1,h.D2])
  rw [show -(17*(D:ℝ)^2) + -(17*(D:ℝ)^2) = -34*(D:ℝ)^2 by ring] at hp
  linarith only [he,hp,hk,he',hl]

variable [Group.IsSolvable G] (P : Table G A) (f : G → Bool)

theorem bound_at_scale {I : Type} [Fintype I] [DecidableEq I]
    (h : Scale d D (Fintype.card I) K L)
    (hd : Data P (base P f) (P.active (value f)) r K)
    (hs : small (letters P (base P f)) K d)
    (hb : MonoidHeat.ShortBound (letters P (base P f)) K d)
    (hg : (MonoidHeat.walk (letters P (base P f)) (Fintype.card I)).E
      (gap (letters P (base P f)) (Fintype.card I)) ≤ exp (-40*(D:ℝ)^2)) :
    P.magnitude (value f) < exp (17*(D:ℝ)^2) := by
  let η := letters P (base P f)
  have hr : RareBad η K (fun w => w ≠ bad) := by
    intro m hm
    exact (Law.prob_mono _ (fun _ he => not_not.mp he)).trans (hd.rare_bad hm)
  obtain ⟨dec,hdec⟩ := exists_usable h hd.decoder hr
  have hn (a : Key P) (ha : 0 < η a) : size (tone P f a) = 1 := size_tone P f ha
  have hl := square_lower h hs hb hdec (coeff_tone P f) hn
  have hu := square_upper (coeff_tone P f) hn h hs hb hd.decoder hdec hg
  refine compare h ((hl.trans hu).trans (add_le_add_left ?_ _))
  have ht : ((2:ℕ):ℝ) ≤ K^3 := by
    norm_num
    exact (show 2 ≤ K by linarith only [hd.big]).trans (le_self_pow₀ hd.hk (by decide))
  exact (cancellation P f).trans (add_le_add_right (hd.rare_bad ht) _)

theorem restriction (hr : (productMatrix f).rank ≤ r) (hd : 1 ≤ d) (hk : 1 ≤ K)
    (hl : 10^15 * (10^9 * (d:ℝ))^3 ≤ log K) (hb : (r:ℝ) ≤ K^d)
    (ht : P.DegreeNoFold (P.probability f) (P.active (value f)) (K^500) (K^500)⁻¹) :
    P.magnitude (value f) < exp (17*(10^9*(d:ℝ))^2) := by
  let D := 10^9*d
  have hD : (D:ℝ) = 10^9*(d:ℝ) := by unfold D; push_cast; norm_num
  have hg := from_sign P f hr hd hk hl hb ht
  have hs := law_small P hg hb
  have hlog := (parameters hd hk hl hb hg.rank).1
  have hshort := MonoidHeat.short_bound _ hk hlog (Nat.one_le_cast.mpr hd) hg.separated
  obtain ⟨n,hscale,hgap⟩ := select_scale hd (D:=D) rfl hk (by rwa [hD]) hs hshort
  rw [← hD]
  rw [← Fintype.card_fin n] at hscale hgap
  exact bound_at_scale P f hscale hg hs hshort hgap

end LogRank.SolvableSquare

namespace LogRank
open GroupEntropy GroupEntropy.Table Real

theorem solvable_inverse : Solvable.Inverse := by
  intro G A _ _ _ _ P f r d K hr hd hk hl hb ht
  refine (SolvableSquare.restriction P f hr hd hk hl hb ht).le.trans ?_
  rw [← Real.le_log_iff_exp_le (zero_lt_one.trans_le hk)]
  have h : 1 ≤ 10^9*(d:ℝ) := by linarith only [(Nat.one_le_cast.mpr hd : (1:ℝ) ≤ d)]
  linarith only [hl,pow_le_pow_right₀ h (show 2 ≤ 3 by decide),sq_nonneg (10^9*(d:ℝ))]

end LogRank
