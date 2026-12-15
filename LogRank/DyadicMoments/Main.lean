module
public import LogRank.DyadicMoments.Compare
public import LogRank.DyadicMoments.Walsh
public import LogRank.DyadicMoments.Numbers
public import LogRank.ParkMany.Main

/-! A nonconstant sign forces a large dyadic normalizer. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {r N T : ℕ} {L : ℝ} {f : G → Bool} {w : Law (freq f)}

lemma product_bound (hb : ∀ x : G, x+x=0) (w : Law (freq f)) (N m b : ℕ)
    (hu : power (fun a => exp (-price w N a)) (m*b) 0 ≤ exp 1) :
    (b:ℝ)^m * (power (cut (walsh f)) m 0)^2 ≤ Z (spectrum f) w N ^ m * exp 1 := by
  have h := amplified (walsh f) (price w N) (price_zero w N) m b
  simp only [walsh_sq hb] at h
  exact h.trans (mul_le_mul_of_nonneg_left hu (pow_nonneg (Z_pos (spectrum f) w N).le _))

theorem inverse_normalizer (hG : ∀ x : G, x+x=0) (hr : 2 ≤ r)
    (hs : sparsity f ≤ r) (hf : ¬∀ x, f x = f 0) (hL : 1000 ≤ L)
    (hl : log (2*(r:ℝ)) ≤ L) (hn : 1 ≤ N) (htop : (topTime N:ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (ht' : (T:ℝ) ≤ 2*L^16)
    (hm : Minimum (spectrum f) w N T (1/L^10))
    (hreg : Regular (spectrum f) w N T L) :
    1 / Z (spectrum f) w N ≤ 170*log (2*(r:ℝ))/L := by
  have hc := (card_spectrum f).trans hs
  have hq := hm.entropy_top hr hc hL htop hl
  have he := hm.entropy_outer hr hc hL htop hl ht'
  obtain ⟨m,hpos,hev,hlo,hhi⟩ := degree hr
  have ht' := magnitude hr hlo (lower hG hs hf hev)
  refine budget_of_blocks (by linarith only [hL]) hpos (one_le_Z hm.pos _ _) hhi ?_
  intro b hb hmb
  have : NeZero (m*b) := ⟨(Nat.mul_pos hpos hb).ne'⟩
  have hu : (Fintype.card (Fin (m*b)):ℝ) ≤ L := by rw [Fintype.card_fin]; exact hmb
  have hz := zero_bound (Fin (m*b)) hreg (freq_binary hG f) hm.pos hn hL htop ht hq he hu
  exact block_size hpos (Z_pos _ _ _) ht' (product_bound hG w N m b hz)

/-- A direct small-normalizer certificate for exact constancy. -/
theorem constant (hG : ∀ x : G, x+x=0) (hr : 2 ≤ r)
    (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2*(r:ℝ)) ≤ L)
    (hm : Minimum (spectrum f) w (scales L) ⌈L^16⌉₊ (1/L^10))
    (hreg : Regular (spectrum f) w (scales L) ⌈L^16⌉₊ L)
    (hz : 170 * log (2*(r:ℝ)) / L < 1 / Z (spectrum f) w (scales L)) :
    ∀ x, f x = f 0 := by
  by_contra hf
  have h₁ : 1 ≤ L := by linarith
  exact hz.not_ge (inverse_normalizer hG hr hs hf hL hl (scales_pos L)
    (top_le h₁) (Nat.le_ceil _) (time_bounds h₁).2 hm hreg)

end LogRank.Dyadic.Moments
