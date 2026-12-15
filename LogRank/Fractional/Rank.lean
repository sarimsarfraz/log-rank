module
public import LogRank.Fractional.Reconstruction
public import LogRank.Fractional.Parameters

/-!
# A fractional cover controls ordinary rank over every field

If each entry is contained with probability at least δ in a sampled
rectangle of rank at most r, then over the whole matrix

    log(2 + rank M) ≤ 48 δ⁻² log(2r/δ).

The sampling distribution is arbitrary. The bound requires no sign
condition, uniformity of coverage, or assumption on dimensions.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Entropy Entropy.Law Stretched Real
open scoped Classical

variable {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω] {K : Type*} [Field K]
  (M : Matrix X Y K) (μ : Law Ω) {r : ℕ} {δ : ℝ}

theorem Rectangles.rank_bound (D : Rectangles Ω X Y)
    (hr : 1 ≤ r) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (h : D.Covers μ δ) (hb : D.Bounded M r) :
    log (2 + (M.rank:ℝ)) ≤ 48 * (δ⁻¹)^2 * log (2 * (r:ℝ) / δ) := by
  have hu := (one_le_inv₀ hδ).mpr hδ₁
  have hp := Size.valid hr hu
  rw [inv_inv] at hp
  rw [div_eq_mul_inv]
  exact Size.log_rank_le hr hu (D.rank_le_of_parameters μ M hp h hb)

/-- Only rectangles of positive mass need to satisfy the rank bound. -/
theorem rank_bound (A : Ω → Finset X) (B : Ω → Finset Y)
    (hr : 1 ≤ r) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hrank : ∀ w, 0 < μ w →
      (M.submatrix (fun x : A w => x.val) (fun y : B w => y.val)).rank ≤ r)
    (hcover : ∀ x y, δ ≤ μ.prob (fun w => x ∈ A w ∧ y ∈ B w)) :
    log (2 + (M.rank:ℝ)) ≤ 48 * (δ⁻¹)^2 * log (2 * (r:ℝ) / δ) := by
  let D : Rectangles Ω X Y := ⟨fun w => if 0 < μ w then A w else ∅,B⟩
  refine D.rank_bound M μ hr hδ hδ₁ ?_ ?_
  · intro x y
    refine (hcover x y).trans (prob_mono_on _ fun w hw h => ?_)
    simpa only [D,ite_eq_left hw] using h
  intro w
  change rankOn M (if 0 < μ w then A w else ∅) (B w) ≤ r
  by_cases hw : 0 < μ w
  · rw [ite_eq_left hw]
    exact hrank w hw
  rw [ite_eq_right hw]
  exact (rankOn_le_card _ _ _).trans (by simp)

theorem rank_polynomial (A : Ω → Finset X) (B : Ω → Finset Y)
    (hr : 1 ≤ r) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hrank : ∀ w, 0 < μ w →
      (M.submatrix (fun x : A w => x.val) (fun y : B w => y.val)).rank ≤ r)
    (hcover : ∀ x y, δ ≤ μ.prob (fun w => x ∈ A w ∧ y ∈ B w)) :
    2 + (M.rank:ℝ) ≤ (2 * (r:ℝ) / δ) ^ (48 * (δ⁻¹)^2) := by
  rw [rpow_def_of_pos (by positivity),← log_le_iff_le_exp (by positivity),mul_comm (log _)]
  exact rank_bound M μ A B hr hδ hδ₁ hrank hcover

/-- Unbundled statement with just finite sums, ranks and real logarithms. -/
theorem rank_bound_weights (w : Ω → ℝ) (A : Ω → Finset X) (B : Ω → Finset Y)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hr : 1 ≤ r) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hrank : ∀ i, 0 < w i →
      (M.submatrix (fun x : A i => x.val) (fun y : B i => y.val)).rank ≤ r)
    (hcover : ∀ x y, δ ≤ ∑ i, if x ∈ A i ∧ y ∈ B i then w i else 0) :
    log (2 + (M.rank:ℝ)) ≤ 48 * (δ⁻¹)^2 * log (2 * (r:ℝ) / δ) := by
  let μ : Law Ω := ⟨w,hw,ht⟩
  refine rank_bound M μ A B hr hδ hδ₁ hrank ?_
  intro x y
  refine (hcover x y).trans_eq (sum_congr rfl fun i _ => ?_)
  by_cases h : x ∈ A i ∧ y ∈ B i
  · rw [ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h]

end LogRank.Fractional
