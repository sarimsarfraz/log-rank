module

public import LogRank.TransversalParity.Numeric

/-!
# The equal-magnitude obstruction through degree fifteen
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Triple

set_option maxHeartbeats 500000 in
lemma small_magnitude {d : ℕ} (h : 1 ≤ d) (hd : d ≤ 15) :
    (4:ℤ)^(d-1) < 3^d * 25 := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
      d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma integral_fifteen [Fintype I] [Nonempty I] {a : I → Fin 3 → X}
    (hd : Fintype.card I ≤ 15) (ha : Function.Injective (Function.uncurry a))
    {b : Finset X → ℤ} (h : BitPolynomial (ground a) b (Fintype.card I))
    (hz : ∀ U ⊆ ground a, U.card = Fintype.card I →
      (¬ ∃ x : I → Fin 3, U = word a x) → b U = 0)
    (p : ℤ) (hp : 0 < p) (he : ∀ x, |b (word a x)| = p) : False := by
  have hd' : 1 ≤ Fintype.card I := Fintype.card_pos
  have hs (U) (hu : U ∈ full a) : p^2 ≤ (b U)^2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact le_of_eq (by rw [← he x,sq_abs])
  have hk := split_budget ha h hs
  have hn : 0 ≤ Adjacent.mass (ground a) (Fintype.card I)
      (Energy.scaled (ground a) b (Fintype.card I)) := sum_nonneg fun _ _ => sq_nonneg _
  have ht : p^2 < 25 := by
    refine lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ (3:ℤ)^Fintype.card I)
    exact lt_of_le_of_lt ((le_add_of_nonneg_left hn).trans hk) (small_magnitude hd' hd)
  have hf (x) : b (word a x) = p ∨ b (word a x) = -p :=
    abs_eq_abs.mp ((he x).trans (abs_of_pos hp).symm)
  have hh : Pattern a b p := by
    intro U hu hc
    split
    · rename_i hh
      obtain ⟨x,rfl⟩ := hh
      rcases hf x with h|h
      · simp [h]
      exact ⟨-1,by rw [h]; ring⟩
    rename_i hh
    simp [hz U hu hc hh]
  obtain ⟨x,hx⟩ := odd_obstruction a ha b h (fun U hu hc hh => by simp [hz U hu hc hh])
  have hp' : 2 ∣ p := by rcases hf x with h|h <;> omega
  have hp'' : p < 5 := by nlinarith
  rcases (show p = 2 ∨ p = 4 by omega) with rfl|rfl
  · exact modulo_four a (by omega) ha b h hh
  exact modulo_eight a hd ha b h hh

theorem equal_fifteen : EqualFifteen := by
  intro I X _ _ a hd ha c lo hi hv hc he
  rintro ⟨t,ht,hh⟩
  obtain ⟨b,r,h,hr,hs⟩ := to_bits hv hc
  have hp : 1 ≤ Fintype.card I := Fintype.card_pos
  have hk (x : I → Fin 3) : |r| * |(b (word a x):ℝ)| = t := by
    rw [← abs_mul,hs _ (word_sub _ _) (card_pos.mp (by rw [word_card ha]; exact hp)),hh]
  have he' (U) (hU : U ⊆ ground a) (hcard : U.card = Fintype.card I)
      (hn : ¬ ∃ x : I → Fin 3, U = word a x) : b U = 0 := by
    have hz : c U = 0 := by_contra (fun hn' => hn (he _ hU hn' hcard))
    have heq := hs U hU (card_pos.mp (by omega))
    rw [hz] at heq
    exact_mod_cast (mul_eq_zero.mp heq).resolve_left hr
  let y : I → Fin 3 := fun _ => 0
  have hn : b (word a y) ≠ 0 := by
    intro hz
    have ht' := hk y
    simp [hz] at ht'
    exact ht.ne ht'
  refine integral_fifteen hd ha h he' _ (abs_pos.mpr hn) ?_
  intro x
  have heq : |(b (word a x):ℝ)| = |(b (word a y):ℝ)| :=
    mul_left_cancel₀ (abs_ne_zero.mpr hr) ((hk x).trans (hk y).symm)
  exact_mod_cast heq

#print axioms integral_fifteen
#print axioms equal_fifteen

end LogRank.Transversal
