module
public import LogRank.SolvableSquare.Replace
public import LogRank.MonoidRows.Rigidity
public import LogRank.MonoidRows.Duplication

/-!
# Upper bound for the expected norm of the polynomial square

The entire loss consists of the posterior gap, incorrect slots and
failed support or decoding. The contribution outside these errors
is bounded by the normalized coefficient bundles.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open MonoidRows Entropy.Law
variable {I : Type} [Fintype I] [DecidableEq I]

open Stretched (Scale small)
open Real
variable {η : Law (Key P)} {K : ℝ} {D : ℕ} {u : Key P → G → ℂ} {dec : Key P → Key P → Key P}
    {X : I → Key P}
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < η a → size (u a) = 1)

variable {d n : ℕ} {L : ℝ}

theorem inverse_small (h : Scale d D n K L) :
    K⁻¹ ≤ exp (-40*(D:ℝ)^2) := by
  rw [← exp_log h.Kpos,← exp_neg]
  exact exp_le_exp.mpr (by linarith only [h.hK,h.D3,sq_nonneg (D:ℝ)])

theorem missed (h : Scale d D (Fintype.card I) K L)
    {slot : (I → Key P) → Key P → Finset I} {j k : I}
    (hr : (draw η I).prob (fun t => ¬ Regular η K D slot j k t) ≤ exp (-40*(D:ℝ)^2))
    (hc : ∀ i : I, (draw η I).prob (fun t =>
      ¬ Usable η K (fun x => x ≠ bad) dec i t) ≤ K^(-(5:ℝ))) :
    (draw η I).prob (fun t => ¬ Correct η K D dec slot j k t) ≤ 3*exp (-40*(D:ℝ)^2) := by
  let μ := draw η I
  let fail (i : I) (t : (I → Key P) × (I → Key P)) :=
    ¬ Usable η K (fun x => x ≠ bad) dec i t
  have he := (Stretched.prob_or μ _ _).trans (add_le_add hr
    ((Stretched.prob_or μ (fail j) (fail k)).trans (add_le_add (hc j) (hc k))))
  have ht : K^(-(5:ℝ)) ≤ K⁻¹ :=
    (rpow_le_rpow_of_exponent_le h.hk (by norm_num : -(5:ℝ) ≤ -1)).trans_eq (rpow_neg_one _)
  refine le_trans (μ.prob_mono ?_) (he.trans ?_)
  · intro t hf
    by_contra! he'
    exact hf ⟨he'.1,not_not.mp he'.2.1,not_not.mp he'.2.2⟩
  linarith only [ht,inverse_small h]

include hu hn in
theorem square_upper (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.ShortBound η K d) (hd : Decoder η K)
    (hc : ∀ i : I, (draw η I).prob (fun t =>
      ¬ Usable η K (fun x => x ≠ bad) dec i t) ≤ K^(-(5:ℝ)))
    (hg : (MonoidHeat.walk η (Fintype.card I)).E (gap η (Fintype.card I)) ≤ exp (-40*(D:ℝ)^2)) :
    squareMean η K D u dec I ≤ (∑ s, size (bundle η u s)) + 7*exp (-40*(D:ℝ)^2) := by
  have hnI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp h.n_two
  obtain ⟨j,k,hjk⟩ := exists_pair_ne I
  obtain ⟨slot,hslot⟩ := slot_exists h hs hb hd
  have ht := missed (j:=j) (k:=k) (slot:=slot) h (hslot j k hjk) hc
  linarith only [compare_gap hu hn K D dec hjk,
    replacement hu hn K D dec slot hjk,ht,hg]

end LogRank.SolvableSquare
