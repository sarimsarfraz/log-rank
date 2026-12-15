module
public import LogRank.AltChart.Extra
public import LogRank.AltTuple.Expand

/-! Polynomial translation span for a rectangular factor on one large layer. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open Charts GroupEntropy Matrix Real
open scoped Matrix

variable [Fintype I] [Fintype G]
    {p : T →* Alt I α} {a : G → T} {S : Marks I α}
    {ι κ μ : Type} [Fintype μ] [DecidableEq μ]

theorem width {e : ℕ} (he : 0 < e) (hm : 2 ≤ Fintype.card α)
    (hs : mass S ≤ 2 * log e) (ha : Tracks p a charge)
    (β : URep (Free S) μ) (hb : 0 < Fintype.card μ)
    (hsmall : 10^4 * (1 + log (Fintype.card μ:ℝ))^2 ≤ (Fintype.card α:ℝ))
    (hsize : ∀ i, Fintype.card α ≤ 2 * (S i)ᶜ.card)
    (M : T → Matrix ι κ ℂ) (O : T → Matrix μ μ ℂ →ₗ[ℂ] Matrix ι κ ℂ)
    (h : ∀ (t : T) (s : away p S), M (t * s.val) = O t (β.mat (project p S s))) :
    Width (M ∘ a) ((e * Fintype.card μ)^40962) := by
  obtain ⟨Y,_,U,F,hY,hU,hF,hβ⟩ :=
    AltTuple.expand (α := fun i => ↥((S i)ᶜ)) β hsmall (fun i => by
      rw [Fintype.card_coe]; exact hsize i)
  obtain ⟨d,hd,hq⟩ := ha S
  let L (y : Y) (g : G) := O (d g) (F y (remainder hq g))
  have hL : M ∘ a = fun x => ∑ y, L y x := by
    ext x : 1
    have hr := h (d x) ⟨(d x)⁻¹*a x,hq x⟩
    change M (d x * ((d x)⁻¹ * a x)) = O (d x) (β.mat (remainder hq x)) at hr
    rw [mul_inv_cancel_left,hβ,map_sum] at hr
    exact hr
  rw [hL]
  apply width_mono _ (full_price he hY)
  apply width_sum
  intro y
  have hu : mass (extra S (U y)) ≤ 40 * log (Fintype.card μ:ℝ) := by
    simpa only [mass,extra,card_map] using hU y
  apply width_mono _ (record_price hm he hb hs hu)
  exact (combined hq ha hd (U y) (F y) (hF y)).width alphabet_pos (fun t => O t.1 t.2)

end LogRank.AltChart
