module
public import LogRank.BalanceBook.Energy

/-!
# Throwing away whole fibers

A list with excessive residual norm is dropped in its entirety.
Its lost probability is controlled by the original total residual.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceBook
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace

variable {I G : Type} [Fintype G] [Nonempty G]
variable {A : Type} [Fintype I] [Fintype A]

omit [Fintype G] [Nonempty G] in
theorem summing (t : I → A) (B : A → Finset I)
    (hs : ∀ a, ∀ i ∈ B a, t i = a) (f : I → ℝ) :
    (∑ a, ∑ i ∈ B a, f i) = ∑ i, if i ∈ B (t i) then f i else 0 := by
  have he (a : A) : B a = univ.filter (fun i => t i = a ∧ i ∈ B (t i)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hi => ⟨hs _ _ hi,by rwa [hs _ _ hi]⟩,fun ⟨hi,hj⟩ => hi ▸ hj⟩
  conv_lhs => arg 2; ext a; rw [he a,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    by_cases hi : i ∈ B (t i) <;> simp [hi]

omit [Fintype G] [Nonempty G] in
theorem conservation (p : Law I) (t : I → A) (B : A → Finset I)
    (hs : ∀ a, ∀ i ∈ B a, t i = a) :
    (∑ a, ∑ i ∈ B a, p i) + p.prob (fun i => i ∉ B (t i)) = 1 := by
  rw [summing t B hs, prob, ← sum_add_distrib, ← p.total]
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ B (t i) <;> simp [hi]

def prune (p : Law I) (u : I → G → ℂ) (δ : ℝ) (s : Finset I) : Finset I :=
  if size (mix u p s) ≤ δ * ∑ i ∈ s, p i then s else ∅

theorem prune_sub (p : Law I) (u : I → G → ℂ) (δ : ℝ) (s : Finset I) :
    prune p u δ s ⊆ s := by unfold prune; split <;> simp

theorem prune_good (p : Law I) (u : I → G → ℂ) (δ : ℝ) (s : Finset I) :
    size (mix u p (prune p u δ s)) ≤ δ * ∑ i ∈ prune p u δ s, p i := by
  unfold prune
  split
  · assumption
  simp [mix,zero_size]

theorem prune_price (p : Law I) (u : I → G → ℂ) (δ : ℝ) (s : Finset I) :
    δ * ((∑ i ∈ s, p i) - ∑ i ∈ prune p u δ s, p i) ≤ size (mix u p s) := by
  unfold prune
  split
  · simp
  rename_i h
  simpa using (le_of_not_ge h)

theorem prune_miss (p : Law I) (t : I → A) (u : I → G → ℂ) (δ : ℝ)
    (B : A → Finset I) (hs : ∀ a, ∀ i ∈ B a, t i = a) :
    δ * (p.prob (fun i => i ∉ prune p u δ (B (t i))) - p.prob (fun i => i ∉ B (t i))) ≤
      ∑ a, size (mix u p (B a)) := by
  have h₁ := conservation p t B hs
  have h₂ := conservation p t (fun a => prune p u δ (B a))
    (fun a i hi => hs _ _ (prune_sub _ _ _ _ hi))
  have h := sum_le_sum (s := univ) fun a _ => prune_price p u δ (B a)
  rw [← mul_sum,sum_sub_distrib] at h
  exact le_trans (le_of_eq (congrArg (δ * ·) (by linarith only [h₁,h₂]))) h

end LogRank.BalanceBook
