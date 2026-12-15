module
public import LogRank.Heat.Weak
public import LogRank.Heat.Symmetrize

/-!
# Short observations without symmetry of the input law

The mixed step θ puts at least half the input mass on either orientation
of a letter. Its support is contained in the union of S and −S.
The no-fold assumption is needed only for differences of labels in S.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Lemma on learning a label from part of a tuple. The bound uses
the number of visible coordinates even for the empty observation. -/
theorem short_bound (η : Law G) {S : Finset G} {K d : ℝ}
    (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : 1 ≤ d) (hd' : d + 1 ≤ log K)
    (hs : ∀ x, 0 < η x → x ∈ S)
    (hcard : (S.card:ℝ) ≤ K^d) (hnf : NoFold η S K) : ShortBound η K d := by
  have hK' : 2 ≤ K := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hK)]
  obtain ⟨T,hT,hc⟩ := symmetrize_support η hK' hs hcard
  have ho : Oriented η (symmetrize η) := ⟨symmetrize_dom η,fun a => by
    rw [symmetrize_neg]; exact symmetrize_dom η a⟩
  exact short_of_oriented η (symmetrize η) ho hK hl hd hd' hs hT hc hnf

end LogRank.Heat
