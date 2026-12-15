module
public import LogRank.Fractional.Completion.Glue
public import LogRank.ProductSpec

/-!
# A sign completion for almost fully specified products

The proof is over any finite group and uses ordinary real rank. After
completion over the reals, the entrywise square minus one is a
low-rank function supported on the holes. It must vanish everywhere.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset TwoThirds Completion
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {T : Finset G} {k : ℕ}

lemma sign_extension (F : G → ℝ) (f : G → Bool) (he : ∀ z ∈ T, F z = sign (f z))
    (hs : ((products F).rank ^ 2 + 1) * Tᶜ.card < Fintype.card G) :
    ∃ g : G → Bool, (∀ z ∈ T, g z = f z) ∧ productMatrix g = products F := by
  let H (z : G) := F z * F z + -1
  have hf := Factors.full (fun x y => F (x*y))
  have hr : (products H).rank ≤ (products F).rank ^ 2 + 1 := by
    rw [pow_two]
    exact ((hf.mul hf).add (Factors.const (-1))).rank_le
  have hz : ∀ z ∈ T, H z = 0 := by
    intro z ht
    unfold H
    rw [he z ht]
    cases f z <;> norm_num [sign]
  have hv := vanishing T H hz ((Nat.mul_le_mul_right _ hr).trans_lt hs)
  let g (z : G) := decide (F z = 1)
  refine ⟨g,fun z ht => ?_,?_⟩
  · unfold g
    rw [he z ht]
    cases f z <;> norm_num [sign]
  have hg (z : G) : sign (g z) = F z := by
    have ht : (F z - 1)*(F z + 1) = 0 :=
      (show _ = H z by unfold H; ring).trans (hv z)
    rcases mul_eq_zero.mp ht with h|h
    · have : F z = 1 := by linarith
      simp [g,sign,this]
    · have : F z = -1 := by linarith
      norm_num [g,sign,this]
  ext x y
  exact hg (x*y)

theorem sign_completion (f : G → Bool)
    (hr : ∀ A B : Finset G, (∀ x ∈ A, ∀ y ∈ B, x*y ∈ T) →
      rankOn (productMatrix f) A B ≤ k)
    (h : 100 * (k+1)^2 * Tᶜ.card ≤ Fintype.card G) :
    ∃ g : G → Bool, (∀ z ∈ T, g z = f z) ∧ (productMatrix g).rank ≤ 2*k := by
  have hh : 36*k*Tᶜ.card ≤ Fintype.card G :=
    (Nat.mul_le_mul_right _ (by nlinarith : 36*k ≤ 100*(k+1)^2)).trans h
  obtain ⟨F,he,hf⟩ := complete (f := fun z => sign (f z)) hr hh
  have hs : ((products F).rank ^ 2 + 1) * Tᶜ.card < Fintype.card G := by
    have h₁ : 2 * ((products F).rank ^ 2 + 1) ≤ 100 * (k+1)^2 :=
      by nlinarith [Nat.pow_le_pow_left hf 2]
    have h₂ := (Nat.mul_le_mul_right _ h₁).trans h
    rw [mul_assoc] at h₂
    have hp := Fintype.card_pos (α := G)
    omega
  obtain ⟨g,hg,hm⟩ := sign_extension F f he hs
  exact ⟨g,hg,hm ▸ hf⟩

end LogRank.Fractional
