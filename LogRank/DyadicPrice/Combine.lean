module
public import LogRank.DyadicPrice.Bias
public import LogRank.DyadicPrice.Spec

/-! Applying the estimates to a single minimizing noise on the generated frequency group. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w p : Law G} {r : ℕ} {L : ℝ}

theorem estimates (hb : ∀ x : G, x+x=0) (hr : 2 ≤ r)
    (hs : (univ.filter fun a => 0 < p a).card ≤ r)
    (hp : ∀ a, 0 < p a → 1 / (2 * (r:ℝ))^2 ≤ p a)
    (hL : 1000 ≤ L) (hl : log (2*(r:ℝ)) ≤ L)
    (hm : Minimum p w (scales L) ⌈L^16⌉₊ (1/L^10))
    (hreg : Regular p w (scales L) ⌈L^16⌉₊ L) :
    Estimates p w (scales L) r L := by
  have h₁ : 1 ≤ L := by linarith
  have hn := scales_pos L
  have ht := top_le h₁
  obtain ⟨ht₁,ht₂⟩ := time_bounds h₁
  have ht₃ := Nat.le_ceil (L^16)
  have he : 0 ≤ 1/L^10 := by positivity
  obtain ⟨ha,hb'⟩ := hm.support_bounds hr hs hp hL ht hn ht₁
  have hq := hm.entropy_top hr hs hL ht hl
  have ho := hm.entropy_outer hr hs hL ht hl ht₂
  have hf := hreg.full_fiber hb hm.pos hn hL ht ht₃ hq ho
  have hz := hreg.zero_fiber hb hm.pos hn hL ht₃ hq ho
  have hm' (a : G) (hu : a ≠ 0) := hm.nonzero_mass hb hn ht₁ hL ht hz
    (fun x hx => (ha x hx).trans (mul_le_mul_of_nonneg_left hl (by norm_num))) hu
  refine ⟨hm.pos,⟨logZ_nonneg hm.pos _ _,?_⟩,fun U hu => (hreg U hu).1,
    hm.pointwise hn ht₁ he,ha,hb',hf,fun a b hx hy =>
      (hf _).trans (budget_bound hL (D_nonneg hm.pos _) (hb' a b hx hy)),
    hz,hm',bias hL hz hm'⟩
  exact (le_add_of_nonneg_right (fee_nonneg w (scales L) ⌈L^16⌉₊ he)).trans
    (hm.bound hr hs he (fee_budget h₁ ht))

theorem signed_estimates {f : G → Bool} {w : Law (freq f)}
    (hb : ∀ x : G, x+x=0) (hr : 2 ≤ r) (hs : sparsity f ≤ r)
    (hL : 1000 ≤ L) (hl : log (2*(r:ℝ)) ≤ L)
    (hm : Minimum (spectrum f) w (scales L) ⌈L^16⌉₊ (1/L^10))
    (hreg : Regular (spectrum f) w (scales L) ⌈L^16⌉₊ L) :
    SignedEstimates f w (scales L) r L := by
  have h₁ : 1 ≤ L := by linarith
  have h := estimates (freq_binary hb f) hr ((card_spectrum f).trans hs)
    (spectrum_floor hb hs) hL hl hm hreg
  obtain ⟨hc,ho,he⟩ := signed_truncation hb hm hr hs hL hl (top_le h₁) (scales_pos L)
    (time_bounds h₁).1 (budget_pos r L) h.supported
  exact ⟨h,signed_eq _ _ hb,signed_square _ _ hb,hc,ho,he⟩

end LogRank.Dyadic
