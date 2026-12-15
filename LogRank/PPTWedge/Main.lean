module
public import LogRank.PPTWedge.Marginal
public import LogRank.PPTWedge.Perfect
public import LogRank.PPTWedge.Separate

/-!
# A separable accepting effect with a perfectly accepted symmetric extension

The local dimension is exactly the fourth binomial coefficient of 4k.
The product score bound is uniform in k and holds for mixed inputs.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


lemma alternating_four (H : Type) : AltColumns (embed (decode H)) := by
  rintro ⟨d,b⟩
  constructor
  · intro i j k
    have h : decode H ((i,j),(k,d)) = decode H ((j,i),(k,d)) ∘ Equiv.swap 0 1 := by
      funext a
      fin_cases a <;> rfl
    have he := embed_perm (decode H) b _ h
    rw [phase_swap (by decide : (0 : Fin 4) ≠ 1), neg_one_mul] at he
    exact he
  · intro i j k
    have h : decode H ((i,j),(k,d)) = decode H ((i,k),(j,d)) ∘ Equiv.swap 1 2 := by
      funext a
      fin_cases a <;> rfl
    have he := embed_perm (decode H) b _ h
    rw [phase_swap (by decide : (1 : Fin 4) ≠ 2), neg_one_mul] at he
    exact he

lemma sound_four {H : Type} [Fintype H] [DecidableEq H] (α β : State (Space (Fin 4) H)) :
    score (testFour H) α β ≤ 2 / 3 :=
  product_bound _ _ (isometry _) (isometry _) α β
    (marginal_bound _ _ (alternating_four H) α)

lemma local_dimension (k : ℕ) : Fintype.card (Local (Fin k)) = (4 * k).choose 4 := by
  rw [dimension, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

theorem four_example (k : ℕ) : Example k ((4 * k).choose 4) (2 / 3) := by
  obtain ⟨w, hs, hw⟩ := symmetric_perfect (Fin k)
  have hc : (1 - testFour (Letters (Fin k))).PosSemidef :=
    effect_complement _ _ (isometry _) (isometry _)
  refine ⟨Local (Fin k), inferInstance, w, testFour (Letters (Fin k)), local_dimension k, hs,
    effect_psd _ _, ?_, effect_separable _ _,
    sound_four, hw⟩
  convert hc using 2
  congr
  exact Subsingleton.elim _ _

/-- For every k ≥ 2 all ordered pairs score one on a symmetric unit vector,
while a product of any two local states scores at most two thirds. -/
theorem counterexample {k : ℕ} (_hk : 2 ≤ k) :
    Example k ((4 * k).choose 4) (2 / 3) := four_example k

end LogRank.PPT.Wedge
