module
public import LogRank.DyadicRectangles.Summary

/-!
# Two-pairing exclusion at the square-root logarithmic threshold
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
    {f : G → Bool} {w : Law (freq f)} {r : ℕ} {L : ℝ}

/-- All conclusions hold on the same restriction with the same tilt and the
same pair kernel. The posterior lower bound requires a nonconstant sign. -/
structure Results (f : G → Bool) (w : Law (freq f)) (r : ℕ) (L : ℝ) : Prop where
  sub : ∀ h, clean (spectrum f) w (scales L) h ⊆ shortList (spectrum f) w (scales L) h
  count : ∀ h, ((clean (spectrum f) w (scales L) h).card:ℝ) ≤ 4 * budget r L
  mass : pairMass (tilt (spectrum f) w (scales L))
    (fun a b => 1/128 < diss w (scales L) a b) ≤ 6144/L^8
  error : (∑ h, (retained (spectrum f) w (scales L) (signed f w (scales L)) h -
    (if h = 0 then 1 / Z (spectrum f) w (scales L) else 0))^2) ≤ 6144 * budget r L / L^8
  exclude : ∀ a b c d : freq f, a+b=c+d → a ≠ c →
    a ∈ clean (spectrum f) w (scales L) (a+b) → c ∈ clean (spectrum f) w (scales L) (c+d) →
    ¬(a ∈ clean (spectrum f) w (scales L) (a+d) ∧ c ∈ clean (spectrum f) w (scales L) (c+b))
  original : (∑ h, ∑ a, ∑ c, four (spectrum f) w (scales L) (signed f w (scales L))
    a (h-a) c (h-c)) ≤ 448 * budget r L / L^4
  weighted : (∑ h, ∑ a, ∑ c, overlap w (scales L) (signed f w (scales L))
    a (h-a) c (h-c)) ≤ 112 * budget r L / L^4
  opposite_mass : (¬∀ x, f x = f 0) →
    1 / (4 + 32 * budget r L) ≤ opposite (spectrum f) w (scales L) (signed f w (scales L))

theorem results (hG : ∀ x : G, x+x=0) (hr : 2 ≤ r) (hs : sparsity f ≤ r)
    (hL : 1000 ≤ L) (hl : 1000*log (2*(r:ℝ)) ≤ L) (hb : budget r L ≤ L)
    (hm : Minimum (spectrum f) w (scales L) ⌈L^16⌉₊ (1/L^10))
    (hreg : Regular (spectrum f) w (scales L) ⌈L^16⌉₊ L)
    (e : SignedEstimates f w (scales L) r L) :
    Results f w r L := by
  have h₁ : 1 ≤ L := by linarith
  have h₂ : 2 ≤ L := by linarith
  have hl' : log (2*(r:ℝ)) ≤ L := by linarith
  have hp : 0 < L := by linarith
  have ht := time_bounds h₁
  have hn := scales_pos L
  have hg := freq_binary hG f
  have hu := signed_sq w (scales L) hG
  have hB := budget_pos r L
  have hf := splitBound_of_full hB e.supported
  have he := mean_le hm ht.1 (top_le h₁) (fun a ha =>
    (e.single a ha).trans (mul_le_mul_of_nonneg_left hl' (by norm_num)))
  have hx : 128 * mean (spectrum f) w (scales L) ≤ 6144 / L^8 :=
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 128)).trans_eq (by ring)
  have hy : √(mean (spectrum f) w (scales L)) ≤ 7 / L^4 := by
    refine (sqrt_le_iff.mpr ⟨by positivity,he.trans ?_⟩)
    rw [div_pow,← pow_mul]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨subset_short hm.pos hn,count hf hm.pos hn,(omitted _ _ _).trans hx,?_,
    fun _ _ _ _ heq hne => no_second hreg hg hm.pos h₂ hn ht.1 heq hne,?_,?_,?_⟩
  · refine (truncate hf hB hm.pos hn hu (signed_square w _ hG)).trans ?_
    exact (mul_le_mul_of_nonneg_left hx hB.le).trans_eq (by ring)
  · refine (four_bound hreg hg hm.pos h₂ hn ht.1 hf hB hu).trans ?_
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by ring)
  · refine (overlap_bound hreg hg hm.pos h₂ hn ht.1 hf hB hu).trans ?_
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by ring)
  · intro hnc
    refine opposite_bound hG hm hf he hL hn hB hb ?_
    refine (Moments.inverse_normalizer hG hr hs hnc hL hl' hn (top_le h₁)
      (Nat.le_ceil _) ht.2 hm hreg).trans ?_
    rw [div_le_iff₀ hp]
    linarith only [hl,hL]

lemma threshold_large (hr : 2 ≤ r) :
    1000*log (2*(r:ℝ)) ≤ threshold r := by
  have h₀ : 0 ≤ log (2*(r:ℝ)) := by linarith [log_two_le r (by omega)]
  have h := quadratic_le_exp_of_nonneg (sqrt_nonneg (672 * log (2*(r:ℝ))))
  rw [sq_sqrt (by positivity)] at h
  unfold threshold
  linarith only [h,h₀,sqrt_nonneg (672 * log (2*(r:ℝ)))]

theorem dyadic_rectangles (hG : ∀ x : G, x+x=0) (hr : 2 ≤ r) (hs : sparsity f ≤ r) :
    ∃ (J : Type) (_ : AddCommGroup J) (_ : Fintype J) (ι : J →+ G) (x : G),
      Function.Injective ι ∧
      log (Nat.card G:ℝ) - log (Nat.card J:ℝ) ≤ threshold r ^ 100139 * log 2 ∧
      (let g := fun y => f (x + ι y)
       let L := threshold r
       sparsity g ≤ sparsity f ∧ ∃ w : Law (freq g),
         Minimum (spectrum g) w (scales L) ⌈L^16⌉₊ (1/L^10) ∧
         Regular (spectrum g) w (scales L) ⌈L^16⌉₊ L ∧
         SignedEstimates g w (scales L) r L ∧ Results g w r L) := by
  obtain ⟨hL,hl,hp⟩ := threshold_bounds hr
  obtain ⟨J,hJ,hF,ι,x,hi,hcod,hsp,w,hm,hreg,e⟩ := dyadic_walk hG hr hs hL hl
  have hj (y : J) : y+y=0 := hi (by rw [map_add,hG,map_zero])
  exact ⟨J,hJ,hF,ι,x,hi,hcod,hsp,w,hm,hreg,e,
    results hj hr (hsp.trans hs) hL (threshold_large hr) (budget_le hL hp) hm hreg e⟩

end LogRank.Dyadic.Rectangle

#print axioms LogRank.Dyadic.Rectangle.diss_obstruction
#print axioms LogRank.Dyadic.Rectangle.obstruction
#print axioms LogRank.Dyadic.Rectangle.overlap_bound
#print axioms LogRank.Dyadic.Rectangle.opposite_eq
#print axioms LogRank.Dyadic.Rectangle.dyadic_rectangles
