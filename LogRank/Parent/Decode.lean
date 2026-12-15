module

public import LogRank.Parent.Law

/-! A deterministic list decoder for the hidden positions. Each listed
label contributes at most one position tuple, since ambiguous proposals
are discarded. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Parent

variable {A P Ω U : Type} [Fintype P]

/-- Keep exactly the proposals that are listed and unique. -/
def keep (L : Finset A) (f : P → A) (u : P) : Prop :=
  f u ∈ L ∧ ∀ v, f v = f u → v = u

lemma count_keep (L : Finset A) (f : P → A) :
    (∑ u, mark (keep L f u)) ≤ L.card := by
  unfold mark
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn f
  · exact fun _ hu => (mem_filter.mp hu).2.1
  · exact fun _ _ _ hv h => (mem_filter.mp hv).2.2 _ h

/-- A true proposal is either unlisted, kept, or matched by another proposal. -/
lemma decoder_cover (L : Finset A) (f : P → A) (u : P) :
    1 ≤ mark (f u ∉ L) + mark (keep L f u) +
      ∑ v, mark (v ≠ u ∧ f v = f u) := by
  let fail := fun v => mark (v ≠ u ∧ f v = f u)
  have h0 : 0 ≤ ∑ v, fail v := sum_nonneg fun _ _ => mark_nonneg _
  have hk := mark_nonneg (keep L f u)
  by_cases h : f u ∈ L
  · rw [mark_false (not_not.mpr h)]
    by_cases hu : keep L f u
    · rw [mark_true hu, zero_add]
      exact le_add_of_nonneg_right h0
    · have hn : ¬∀ v, f v = f u → v = u := fun he => hu ⟨h, he⟩
      obtain ⟨v, hv⟩ := not_forall.mp hn
      obtain ⟨he, hne⟩ := Classical.not_imp.mp hv
      have hv1 : 1 ≤ ∑ v, fail v := by
        calc
          _ = fail v := (mark_true ⟨hne, he⟩).symm
          _ ≤ _ := single_le_sum (f := fail) (fun _ _ => mark_nonneg _) (mem_univ v)
      exact hv1.trans (le_add_of_nonneg_left (by simpa using hk))
  · rw [mark_true h]
    exact (le_add_of_nonneg_right hk).trans (le_add_of_nonneg_right h0)

variable [Fintype Ω] [Fintype U] {p : Ω → ℝ} {w : U → ℝ} {δ B : ℝ} {K : ℕ}

lemma decode_success (hp : IsLaw p) (L : Ω → Finset A) (f : Ω → P → A) (u : P)
    (hδ : 0 ≤ δ) (hsize : Fintype.card P * δ ≤ 1 / 4)
    (hmiss : avg p (fun x => mark (f x u ∉ L x)) ≤ 1 / 2)
    (hcollision : ∀ v, v ≠ u → avg p (fun x => mark (f x v = f x u)) ≤ δ) :
    1 / 4 ≤ avg p (fun x => mark (keep (L x) (f x) u)) := by
  have hc : (∑ v, avg p (fun x => mark (v ≠ u ∧ f x v = f x u))) ≤ 1 / 4 := by
    calc
      _ ≤ ∑ _v : P, δ := by
        apply sum_le_sum
        intro v _
        by_cases h : v = u
        · simp [h, avg_const hp, hδ]
        · simpa only [h, ne_eq, not_false_eq_true, true_and] using hcollision v h
      _ ≤ _ := by simpa using hsize
  have ht := avg_mono hp (fun x => decoder_cover (L x) (f x) u)
  rw [avg_const hp, avg_add, avg_add, avg_sum] at ht
  linarith

/-- Suppose every proposal can be hidden with a table distribution dominated
by the same reference law. A short list and rare collisions force a bound
on the total number of proposals. -/
lemma decode_bound (hp : IsLaw p) (hw : IsLaw w) (table : P → Ω → U)
    (L : U → Finset A) (f : U → P → A)
    (hB : 0 ≤ B) (hdom : ∀ u, ∀ F : U → ℝ, (∀ t, 0 ≤ F t) →
      avg p (fun x => F (table u x)) ≤ B * avg w F)
    (hcard : ∀ t, (L t).card ≤ K)
    (hδ : 0 ≤ δ) (hsize : Fintype.card P * δ ≤ 1 / 4)
    (hmiss : ∀ u, avg p (fun x => mark (f (table u x) u ∉ L (table u x))) ≤ 1 / 2)
    (hcollision : ∀ u v, v ≠ u →
      avg p (fun x => mark (f (table u x) v = f (table u x) u)) ≤ δ) :
    (Fintype.card P : ℝ) * (1 / 4) ≤ B * K := by
  let score := fun u t => mark (keep (L t) (f t) u)
  have hscore (u : P) : 1 / 4 ≤ B * avg w (score u) := by
    have h := decode_success hp (fun x => L (table u x)) (fun x => f (table u x))
      u hδ hsize (hmiss u) (hcollision u)
    exact h.trans (hdom u (score u) (fun _ => mark_nonneg _))
  calc
    _ = ∑ _u : P, (1 / 4 : ℝ) := by simp
    _ ≤ ∑ u, B * avg w (score u) := sum_le_sum fun u _ => hscore u
    _ = B * avg w (fun t => ∑ u, score u t) := by rw [← mul_sum, avg_sum]
    _ ≤ B * (K : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hB
      rw [← avg_const hw (K : ℝ)]
      exact avg_mono hw fun t => (count_keep (L t) (f t)).trans (Nat.cast_le.mpr (hcard t))

end LogRank.Parent
