module
public import LogRank.DyadicNecessary.Gap
public import LogRank.DyadicRectangles.Main

/-! A nonconstant regular restriction has quantitatively nontrivial positive Walsh mass. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Park Moments

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {r : ℕ} {L : ℝ} {f : G → Bool} {w : Law (freq f)}

def Obstruction (p w : Law G) (N : ℕ) (B : ℝ) : Prop :=
  1/(16*B) ≤ priceMass (price w N) ∧
  1/(64*B^2) ≤ activeMass (price w N) (tilt p w N) ∧
  1/(16*B^2) ≤ priceLoss (price w N) (tilt p w N)

theorem necessary (hG : ∀ x : G, x+x=0) (hr : 2 ≤ r) (hs : sparsity f ≤ r)
    (hL : 1000 ≤ L) (hl : 340*log (2*(r:ℝ)) ≤ L) (hb : budget r L ≤ L)
    (hm : Minimum (spectrum f) w (scales L) ⌈L^16⌉₊ (1/L^10))
    (hreg : Regular (spectrum f) w (scales L) ⌈L^16⌉₊ L)
    (hf : ¬∀ x, f x = f 0) :
    Obstruction (spectrum f) w (scales L) (budget r L) := by
  have h₁ : 1 ≤ L := by linarith
  have hl' : log (2*(r:ℝ)) ≤ L := by linarith
  have ht := time_bounds h₁
  have hn := scales_pos L
  have htop := top_le h₁
  have hB := budget_pos r L
  have h := (signed_estimates hG hr hs hL hl' hm hreg).supported
  have hz : 1 / Z (spectrum f) w (scales L) ≤ 1/2 := by
    refine (inverse_normalizer hG hr hs hf hL hl' hn htop (Nat.le_ceil _) ht.2 hm hreg).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hl]
  exact necessary_arith hL hB hb (one_div_nonneg.mpr (Z_pos _ _ _).le) hz
    (signed_approx_scale hG hm hr hs hL hl' htop hn ht.1 hB h)
    (signed_active_scale hG hm hr hs hL hl' htop hn ht.1 hB h)
    (signed_price_loss_scale hG hm hr hs hL hl' htop hn ht.1 hB h)

/-- The same law must pass the rectangle tests and exhibit the three obstructions,
unless the chosen restriction is already constant. -/
theorem restricted_obstruction (hG : ∀ a : G, a+a=0) (hr : 2 ≤ r) (hs : sparsity f ≤ r) :
    ∃ (J : Type) (_ : AddCommGroup J) (_ : Fintype J) (ι : J →+ G) (x : G),
      Function.Injective ι ∧
      log (Nat.card G:ℝ) - log (Nat.card J:ℝ) ≤ threshold r ^ 100139 * log 2 ∧
      (let g := fun y => f (x + ι y)
       let L := threshold r
       sparsity g ≤ sparsity f ∧ ∃ w : Law (freq g),
         Minimum (spectrum g) w (scales L) ⌈L^16⌉₊ (1/L^10) ∧
         Regular (spectrum g) w (scales L) ⌈L^16⌉₊ L ∧
         SignedEstimates g w (scales L) r L ∧ Rectangle.Results g w r L ∧
         ((∀ y, g y = g 0) ∨ Obstruction (spectrum g) w (scales L) (budget r L))) := by
  obtain ⟨J,hJ,hF,ι,x,hi,hcod,hsp,w,hm,hreg,e,ht⟩ := Rectangle.dyadic_rectangles hG hr hs
  obtain ⟨hL,_,hb⟩ := threshold_bounds hr
  have hj (y : J) : y+y=0 := hi (by rw [map_add,hG,map_zero])
  exact ⟨J,hJ,hF,ι,x,hi,hcod,hsp,w,hm,hreg,e,ht,or_iff_not_imp_left.mpr
    (necessary hj hr (hsp.trans hs) hL (half_budget hr) (budget_le hL hb) hm hreg)⟩

end LogRank.Dyadic
