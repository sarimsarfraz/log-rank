module
public import LogRank.BalanceBook.Weighted
public import LogRank.Stretched.Scale

/-!
# The total cancellation estimate

After pruning, only the lengths of two-letter lists enter the
Cauchy–Schwarz bound. No loss from a longer parent list occurs.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceBook
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace

variable {I G : Type} [Fintype G] [Nonempty G]

theorem square_sum (s : Finset I) (f : I → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem side_square (s : Finset I) (f g : I → ℝ) (δ : ℝ) :
    (δ * (∑ i ∈ s, f i) + 2 * ∑ i ∈ s, |g i|)^2 ≤
      (s.card:ℝ) * ∑ i ∈ s, (2*δ^2*f i^2 + 8*g i^2) := by
  have hf := mul_le_mul_of_nonneg_left (square_sum s f) (sq_nonneg δ)
  have hg := square_sum s (fun i => |g i|)
  simp only [sq_abs] at hg
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hf,hg,sq_nonneg (δ * (∑ i ∈ s, f i) - 2 * ∑ i ∈ s, |g i|)]

theorem change_energy (u : I → G → ℂ) (p q : I → ℝ) (s : Finset I)
    {c δ R : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hr : (s.card:ℝ) ≤ R) (hu : ∀ i ∈ s, size (u i) = 1)
    (h : size (mix u p s) ≤ δ * ∑ i ∈ s, p i) :
    energy (mix u q s) ≤ R * ∑ i ∈ s, (2*δ^2*q i^2 + 8*(q i - p i*c)^2) := by
  rw [← size_sq]
  exact (pow_le_pow_left₀ (size_nonneg _) (adjust_cancel u p q s hc hd hd' hu h) 2).trans
    ((side_square s q (fun i => q i - p i*c) δ).trans
      (mul_le_mul_of_nonneg_right hr (sum_nonneg fun i _ => by positivity)))

variable [Fintype I] {A : Type} [Fintype A]

omit [Fintype G] [Nonempty G] in
theorem list_sum (B : A → Finset I) (t : I → A)
    (hs : ∀ a, ∀ i ∈ B a, t i = a) (f : I → ℝ) (hn : ∀ i, 0 ≤ f i) :
    (∑ a, ∑ i ∈ B a, f i) ≤ ∑ i, f i := by
  refine le_trans (sum_le_sum (fun a _ => sum_le_sum_of_subset_of_nonneg
    (show B a ⊆ univ.filter fun i => t i = a from fun i hi =>
      mem_filter.mpr ⟨mem_univ _,hs a i hi⟩) (fun i _ _ => hn _))) ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

theorem total_energy (u : I → G → ℂ) (p q : I → ℝ) (B : A → Finset I)
    (t : I → A) (V : A → ℝ) {δ R : ℝ} (hv : ∀ a, 0 ≤ V a) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hr : ∀ a, ((B a).card:ℝ) ≤ R) (hs : ∀ a, ∀ i ∈ B a, t i = a)
    (hu : ∀ a, ∀ i ∈ B a, size (u i) = 1)
    (h : ∀ a, size (mix u p (B a)) ≤ δ * ∑ i ∈ B a, p i) (hR : 0 ≤ R) :
    (∑ a, energy (mix u q (B a))) ≤ R *
      (2*δ^2*(∑ i, q i^2) + 8*(∑ i, (q i - p i*V (t i))^2)) := by
  let f (i) := 2*δ^2*q i^2 + 8*(q i - p i*V (t i))^2
  have hl (a : A) : energy (mix u q (B a)) ≤ R * ∑ i ∈ B a, f i := by
    refine (change_energy u p q (B a) (hv a) hd hd' (hr a) (hu a) (h a)).trans_eq ?_
    exact congrArg (R * ·) (sum_congr rfl fun i hi => by unfold f; rw [hs a i hi])
  refine (sum_le_sum (fun a _ => hl a)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((list_sum B t hs f (by intro i; unfold f; positivity)).trans_eq ?_) hR
  rw [mul_sum,mul_sum,← sum_add_distrib]

theorem numerical {D : ℝ} (hD : 10 ≤ D) {u : ℝ} (hu : u ≤ exp (-190*D)) :
    exp D * (2*exp (-100*D)^2*1 + 8*u) ≤ exp (-100*D) := by
  have h : exp (-100*D)^2 ≤ exp (-190*D) := by
    rw [sq,← exp_add,exp_le_exp]; linarith
  refine le_trans (mul_le_mul_of_nonneg_left (show 2*exp (-100*D)^2*1 + 8*u ≤
      10 * exp (-190*D) by linarith only [hu,h]) (exp_pos _).le) ?_
  rw [mul_left_comm,← exp_add]
  exact Stretched.absorb_exp (by linarith only [hD])

end LogRank.BalanceBook
