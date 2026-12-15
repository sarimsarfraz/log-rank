module
public import LogRank.DyadicMoments.Endpoint
public import LogRank.DyadicTree.Main

/-! The precise remaining crossed-kernel condition for this route to a sharper parity tree. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- A sufficient condition, restricted to minimizing laws passing both subgroup tests.
The character signs, the ambient binary group and all numerical parameters are explicit. -/
def Crossing (r : ℕ) (L : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], (∀ x : G, x+x=0) →
    ∀ f : G → Bool, sparsity f ≤ r → ∀ w : Law (freq f),
      Minimum (spectrum f) w (scales L) ⌈L^16⌉₊ (1/L^10) →
      Regular (spectrum f) w (scales L) ⌈L^16⌉₊ L →
      KernelPositive (spectrum f) w (scales L) ∧ SplitSandwich (spectrum f) w (scales L)

theorem constant_coset {r : ℕ} (hr : 2 ≤ r) (hc : Crossing r (threshold r)) :
    DyadicTree.Constant r (threshold r ^ 100139) := by
  intro G hG hF hb f hs
  obtain ⟨hL,hl,hsq⟩ := threshold_bounds hr
  obtain ⟨J,hJ,hK,ι,x,hi,hcod,hsp,w,hm,hreg,_⟩ := dyadic_walk hb hr hs hL hl
  have hj (y : J) : y+y=0 := hi (by rw [map_add,hb,map_zero])
  obtain ⟨hk,hsw⟩ := hc J hj _ (hsp.trans hs) w hm hreg
  have hh := tests_constant hj hr (hsp.trans hs) hL (half_budget hr) hsq hm hreg hk hsw
  refine ⟨J,hJ,hK,ι,x,hi,hcod,fun y => ?_⟩
  simpa only [map_zero,add_zero] using hh y

/-- Conditional implication. No assertion that the hypothesis holds in general. -/
theorem parity_of_crossing (hc : ∀ r, 2 ≤ r → Crossing r (threshold r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → Bool),
      (QueryAudit.parityDepth f:ℝ) ≤ exp (C * √(log (2*(sparsity f:ℝ)))) :=
  DyadicTree.reduction fun r hr => constant_coset hr (hc r hr)

theorem parity_of_negative
    (hd : ∀ r : ℕ, 2 ≤ r → ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, x+x=0) → ∀ f : G → Bool, sparsity f ≤ r → ∀ w : Law (freq f),
      Minimum (spectrum f) w (scales (threshold r)) ⌈threshold r ^ 16⌉₊ (1/threshold r ^ 10) →
      Regular (spectrum f) w (scales (threshold r)) ⌈threshold r ^ 16⌉₊ (threshold r) →
      NegativeType (price w (scales (threshold r)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → Bool),
      (QueryAudit.parityDepth f:ℝ) ≤ exp (C * √(log (2*(sparsity f:ℝ)))) := by
  apply parity_of_crossing
  intro r hr G hG hF hb f hs w hm hreg
  exact (hd r hr G hb f hs w hm hreg).tests (freq_binary hb f) _

end LogRank.Dyadic.Moments
