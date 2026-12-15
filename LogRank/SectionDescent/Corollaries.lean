module

public import LogRank.SectionDescent.Bounds
public import LogRank.SectionDescent.CorollarySpec
public import LogRank.Sections.Product
public import LogRank.Stretched.Sign.Covers
public import LogRank.TwoThirds.Values

/-!
# Product covers and finite ranges under a section bound
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

open Products

lemma small_closed (B : ℝ) : ProductClosed (fun T _ => Sections.Small T B) where
  pi _ T _ _ h := Sections.Small.pi T h
  prod _ _ _ _ _ _ hg hh := Sections.Small.prod hg hh

/-- Pull the two products back to a direct product of all the factors and
apply the same section bound. -/
theorem cover_on (hi : Inverse) : SectionCoverTwoThirdsOn := by
  intro B hB G X Y _ _ a b l m t s ha hb f
  have h : RankBudget (fun T _ => Sections.Small T B) (fun r => max (B^218) (twoThirdsCost r)) :=
    fun _ _ _ hs => protocol hi hs hB
  exact budget_cover (monotone_const.max twoThirdsCost_mono)
    (fun _ => le_max_of_le_right (exp_pos _).le) (small_closed B) h ha hb f

theorem cover (hi : Inverse) : SectionCoverTwoThirds := by
  intro B hB G _ _ l t ht f
  rw [two_mul, show 4*l = 2*(l+l) by omega]
  exact cover_on hi B hB G G G id id l l t t ht ht f

/-- One binary level test per possible output. The rank estimate uses
polynomial interpolation over the complex numbers. -/
theorem complex_range (hi : Inverse) : SectionComplexTwoThirds := by
  intro b G _ _ B hB hs f hb
  let F := fun x y => f (x*y)
  let S := univ.image f
  let r := (Matrix.of F).rank
  let L := exp (10^17 * (((b:ℝ)+2) * log (2 * ((r:ℝ)+1))) ^ (2/3:ℝ))
  let C := max (B^218) L
  have hm (x y : G) : F x y ∈ S := mem_image_of_mem _ (mem_univ _)
  have ht (v : ℂ) : Protocol (fun x y => decide (F x y = v)) ⌊C⌋₊ := by
    let g (x : G) := decide (f x = v)
    obtain ⟨k,hk,hc⟩ := protocol hi hs hB g
    have hr : (productMatrix g).rank ≤ (r+1)^b + 1 :=
      (TwoThirds.level_rank F S hm v).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _) hb) _)
    exact hk.mono (Nat.le_floor (hc.trans
      (max_le_max le_rfl (TwoThirds.recode hr (Products.rank_pos g)))))
  refine ⟨_, value_protocol_of_levels F S hm ht, ?_⟩
  rw [Nat.cast_mul]
  have hc : 0 ≤ C := le_max_of_le_right (exp_pos _).le
  refine (mul_le_mul (Nat.cast_le.mpr hb) (Nat.floor_le hc) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).trans_eq ?_
  exact mul_max_of_nonneg _ _ (Nat.cast_nonneg _)

theorem real_range (hi : Inverse) : SectionRealTwoThirds := by
  intro b G _ _ B hB hs f hb
  have hc : (univ.image (fun x => (f x:ℂ))).card ≤ b := by
    rw [show (fun x => (f x:ℂ)) = Complex.ofReal ∘ f from rfl, ← image_image]
    exact card_image_le.trans hb
  obtain ⟨k,hk,hcost⟩ := complex_range hi b G B hB hs _ hc
  let M := Matrix.of fun x y => f (x*y)
  change (k:ℝ) ≤ max ((b:ℝ) * B^218) (twoThirdsValueCost b (Complex.ofRealHom.mapMatrix M).rank)
    at hcost
  rw [rank_complexify] at hcost
  exact ⟨k, hk.map Complex.re, hcost⟩

end LogRank.SectionDescent
