module
public import LogRank.Composition.Protocol

/-!
# Multiplication matrices with alternating and small simple factors

These conclusions are unconditional. They use no classification of finite
simple groups. The private maps may have arbitrary domains.
-/
@[expose] public section
noncomputable section
namespace LogRank
open LogRank.Composition Layers Real
open scoped Classical

theorem composition_two_thirds_on {G X Y : Type} [Group G] [Fintype G]
    {B : ℝ} (hp : CompositionBound G B) (f : G → Bool) {r : ℕ}
    (hr : (productMatrix f).rank ≤ r) (x : X → G) (y : Y → G) :
    ∃ k : ℕ, Protocol (fun i j => f (x i * y j)) k ∧
      (k:ℝ) ≤ max (B^5668) (exp (10^23 * log (2*(r:ℝ))^(2/3:ℝ))) := by
  have h := (Products.rank_pos f).trans_le hr
  have hL : 36 ≤ (L r)^40 := le_trans (by norm_num) (threshold_large h)
  rcases le_total B ((L r)^40) with hb|hb
  · obtain ⟨k,hk,hc⟩ := communicate_small (to_profile hp hb hL) f hr x y
    exact ⟨k,hk,le_max_of_le_right hc⟩
  obtain ⟨k,hk,hc⟩ := communicate (to_profile hp le_rfl (hL.trans hb)) f hr x y
  exact ⟨k,hk,hc.trans (transfer h)⟩

theorem composition_two_thirds : CompositionTwoThirds := by
  intro G _ _ B _ h f
  exact composition_two_thirds_on h f le_rfl id id

theorem alternating_two_thirds : AlternatingTwoThirds := by
  intro G _ _ h f
  let r := (productMatrix f).rank
  have hp : CompositionBound G ((L r)^40) :=
    fun H hh S _ _ hn p hp => Or.inr (h H hh S hn p hp)
  have hL : 36 ≤ (L r)^40 :=
    le_trans (by norm_num) (threshold_large (Products.rank_pos f))
  exact communicate_small (to_profile hp le_rfl hL) f le_rfl id id

end LogRank
