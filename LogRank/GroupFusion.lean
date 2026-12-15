module

public import LogRank.GroupFusion.Replace
public import LogRank.GroupFusion.Reference
public import LogRank.GroupFusion.PhaseRetention

/-! Fuse certificates for disjoint visible domains. The reference kernel
is keyed by the two incoming labels. Successful test weights may depend
on all visible coordinates. The incoming and outgoing labels need not
belong to a cancellative monoid. -/

@[expose] public section
noncomputable section
open scoped Classical

namespace LogRank

open GroupFusion Parent

theorem group_fusion_theorem : GroupFusionTheorem := by
  intro C c τ hC hc hτ
  have hC₀ := lt_of_lt_of_le zero_lt_one hC
  let β := τ * (c ^ 4 / C ^ 2) / 4
  let ε := β / (C ^ 2 * 3)
  have hβ : 0 < β := by unfold β; positivity
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, ?_⟩
  intro R hR
  let t := β / (R : ℝ) ^ 2
  have ht : 0 < t := by unfold t; positivity
  let D := max 1 (max (C ^ 2 / t) (1 / β))
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD₂ : C ^ 2 ≤ t * D :=
    (div_le_iff₀' ht).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hD₃ : 1 ≤ D * β :=
    (div_le_iff₀ hβ).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hbudget : C ^ 2 * (3 * ε) + (R : ℝ) ^ 2 * t + 2 * β ≤ τ * (c ^ 4 / C ^ 2) := by
    rw [← mul_assoc, show C ^ 2 * 3 * ε = β from mul_div_cancel₀ _ (by positivity),
      show (R : ℝ) ^ 2 * t = β from mul_div_cancel₀ _ (by positivity)]
    unfold β
    linarith
  refine ⟨β, D, t, hβ, hD₁, ht, ?_⟩
  intro A I M _ _ _ _ key p Q W cost m n E g h J K hp hq hw hl hE hg hh hug huh hd
  obtain ⟨B, hs, hb, hm⟩ := key_prepare hp hC₀ hc hE hg hh hug huh hd
  exact finish B hp hq hw hs hb (sq_nonneg C)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    hl hβ ht (hbudget.trans (mul_le_mul_of_nonneg_left hm hτ.le))
    hD₂ (zero_le_one.trans hD₁) hD₃

/-- Fuse two visible edges using transported unit tensors. The conclusion
returns deterministic new labels, both certificates, and a new event
of successful tests with a uniform probability lower bound. -/
theorem group_phase_fusion (C c α u : ℝ)
    (hC : 1 ≤ C) (hc : 0 < c) (hα : 0 < α) (hu : 0 < u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℕ, 1 ≤ R → ∃ β D t : ℝ, 0 < β ∧ 1 ≤ D ∧ 0 < t ∧
    ∀ (A I M : Type) [Fintype A] [Fintype I] [DecidableEq I] [AddCommMonoid M]
      (key : A → M) (p : A → ℝ) (Q : A → A → A → A → ℝ)
      (valid : A → A → Prop) (ρ : A → A → ℝ)
      (m n : ℕ) (E : (I → A) → Prop) (g h : (I → A) → A) (J K : Finset I)
      (L : (I → A) → Type) [∀ z, Fintype (L z)]
      (P : ∀ z, TensorTest.Probe (L z)) (H : ∀ z, (P z).Ω → Prop)
      (x : ∀ z, (P z).Ω → ℂ) (T : ∀ z, (A × A) → L z → ℂ),
    IsLaw p → KeySwap key p Q → (∀ a b, 0 ≤ ρ a b) →
    (∑ a, ∑ b, p a * p b * rowCost valid ρ ((u * α / 8) ^ 2) a b) ≤ ε →
    (∀ z, E z → valid (g z) (h z) →
      Ready (joint (Q (g z) (h z))) (P z) (H z) (x z) (T z) α u (ρ (g z) (h z))) →
    KeyLists key p (2 * Fintype.card I + m + n) R ε →
    c ≤ mass p E → KeyCert key p E g m C → KeyCert key p E h n C →
    Uses J g → Uses K h → Disjoint J K →
    ∃ (F : (I → A) → Prop) (a b : (I → A) → A),
      β ≤ mass p F ∧ (∀ z, F z → E z ∧ valid (g z) (h z) ∧
        key (g z) + key (h z) = key (a z) + key (b z) ∧ t ≤ Q (g z) (h z) (a z) (b z) ∧
        t ≤ avg (P z).p (fun ω => mark (phaseEvent P H x T z (a z) (b z) ω))) ∧
      KeyCert key p F a (Fintype.card I + m + n) D ∧
      KeyCert key p F b (Fintype.card I + m + n) D := by
  obtain ⟨ε, hε, Hε⟩ := group_fusion_theorem C c ((u * α / 8) ^ 2) hC hc (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro R hR
  obtain ⟨β, D, t, hβ, hD, ht, hf⟩ := Hε R hR
  refine ⟨β, D, t, hβ, hD, ht, ?_⟩
  intro A I M _ _ _ _ key p Q valid ρ m n E g h J K L _ P H x T
    hp hq hρ hcost hr hl hE hg hh hug huh hd
  have hw := phase_retention P H x T hq hα hu hρ hcost hr
  obtain ⟨F, a, b, hm, hs, ha, hb⟩ := hf A I M key p Q _ _ m n E g h J K hp hq hw
    hl hE hg hh hug huh hd
  refine ⟨F, a, b, hm, ?_, ha, hb⟩
  intro z hz
  obtain ⟨hz', he, hw'⟩ := hs z hz
  obtain ⟨hv, hw'', ht'⟩ := phase_retained P H x T hq ht hw'
  exact ⟨hz', hv, he, hw'', ht'⟩

end LogRank
