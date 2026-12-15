module

public import LogRank.MonoidRows.Parents.Prepare

/-!
# Few strong parents

Apply the hidden-position argument to every specified set of D+1 parents,
then sum over those sets. The only estimates on the coupling are its two
product marginals, equality of the sums and the uniform weak-input bound.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open Stretched.Parents
open scoped Classical

variable {G Ω I : Type} [Fintype G] [AddCommMonoid G] [Fintype Ω] [Fintype I]
  [DecidableEq I] {η : Law G} {μ : Law Ω} {X Y : Ω → I → G} {K L : ℝ} {d D : ℕ}

namespace Parents

/-- If all the named inputs are strong on an event of sufficient
probability, the decoder would need a list larger than its cost bound. -/
theorem named (h : Parameters d D K L (Fintype.card I))
    (hb : MonoidHeat.WeakBound η K d) (hc : MonoidHeat.Coupling η μ X Y)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d)
    (j : I) (J : Finset I) (hJ : J.card = D+1) :
    μ.prob (fun x => ∀ i ∈ J, ¬ weak μ X (fun y => Y y j) K i x) ≤ exp (-L/2) := by
  let P := fun x => ∀ i ∈ J, ¬ weak μ X (fun y => Y y j) K i x
  by_contra! hp
  obtain ⟨g,Q,hq,hQ,hg⟩ := predict h hb hc hs j P hp.le
  have hh := hard_of_strong (A := fun y => Y y j) h.hk Q hQ
  obtain ⟨m,hm,hm₁,hm₂⟩ := h.rows
  let r₀ : Fin m := ⟨0,Nat.cast_pos.mp hm⟩
  obtain ⟨F,hF,hlist⟩ := list h hb hc hs j Q hq r₀
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hm₂)
  have hd := decode hc.left hh (rpow_nonneg (zero_le_one.trans h.hk) _) g hg r₀ F hF hlist
  rw [Fintype.card_fin,hJ] at hd
  exact (not_lt_of_ge hd) (h.impossible hm hm₁ hm₂)

theorem union (h : Parameters d D K L (Fintype.card I))
    (hb : MonoidHeat.WeakBound η K d) (hc : MonoidHeat.Coupling η μ X Y)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d) (j : I) :
    μ.prob (fun x => D < (univ.filter fun i => ¬ weak μ X (fun y => Y y j) K i x).card)
      ≤ exp (-L/3) := by
  let s : Finset (Finset I) := univ.powersetCard (D+1)
  let P := fun (J : Finset I) x => ∀ i ∈ J, ¬ weak μ X (fun y => Y y j) K i x
  have hsize : (s.card:ℝ) ≤ (Fintype.card I:ℝ)^(D+1) := by
    rw [show s = univ.powersetCard (D+1) from rfl,card_powersetCard,card_univ,
      ← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.choose_le_pow _ _)
  have hu : μ.prob (fun x => ∃ J ∈ s, P J x) ≤ s.card * exp (-L/2) :=
    prob_union_le μ s P fun J hJ => named h hb hc hs j J (mem_powersetCard.mp hJ).2
  refine (μ.prob_mono ?_).trans (hu.trans
    ((mul_le_mul_of_nonneg_right hsize (exp_pos _).le).trans h.count))
  intro x hx
  obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq (Nat.lt_iff_add_one_le.mp hx)
  exact ⟨J,mem_powersetCard.mpr ⟨subset_univ J,hcard⟩,
    fun i hi => (mem_filter.mp (hJ hi)).2⟩

end Parents

/-- Estimate (14) for an arbitrary finite coupling. -/
theorem few_strong (hd : 1 ≤ d) (hD : D = 10^9 * d) (hL : L = 10^4 * (D:ℝ)^3)
    (hK : 10^15 * (D:ℝ)^3 ≤ log K) (hk : 1 ≤ K)
    (hn : (Fintype.card I:ℝ) ≤ exp (110*(D:ℝ)^2))
    (hb : MonoidHeat.WeakBound η K d) (hc : MonoidHeat.Coupling η μ X Y)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d) (j : I) :
    μ.prob (fun x => D < (univ.filter fun i => ¬ weak μ X (fun y => Y y j) K i x).card)
      ≤ exp (-L/3) := by
  have h1 : (1:ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  exact MonoidRows.Parents.union (Stretched.Parents.Parameters.of_scale hd hD hL hK hk h1 hn) hb hc hs j

end LogRank.MonoidRows

