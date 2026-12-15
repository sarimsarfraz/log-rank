module
public import LogRank.MixedAnd.Core

/-!
# Short lists of public objects

Lists of witnesses specify the restrictions in a deletion round.
Lists of monomials specify all the differences that can be probed.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset MixedSampling
open scoped Classical

variable {J I : Type}

def words (E : Finset J) : ℕ → Finset (List J)
  | 0 => {[]}
  | n + 1 => insert [] (E.biUnion fun u => (words E n).image (List.cons u))

lemma mem_words {E : Finset J} {n : ℕ} {l : List J}
    (h : ∀ j ∈ l, j ∈ E) (hl : l.length ≤ n) : l ∈ words E n := by
  induction n generalizing l with
  | zero => simp [words, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons j l =>
      rw [words]
      refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨j,h j (by simp),?_⟩))
      exact mem_image.mpr ⟨l,ih (fun i hi => h i (by simp [hi])) (by simpa using hl),rfl⟩

lemma card_words (E : Finset J) (n : ℕ) : (words E n).card ≤ (E.card + 1)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,pow_succ,mul_add,mul_one]
    refine (card_insert_le ..).trans (Nat.add_le_add ?_ (one_le_pow₀ (by omega)))
    refine card_biUnion_le.trans ?_
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => card_image_le.trans ih

variable [DecidableEq I]

def catalog (S : Finset (Finset I)) (k : ℕ) : Finset (Finset I) :=
  (S ×ˢ words S k).image fun p => p.1 \ p.2.toFinset.biUnion id

lemma mem_catalog {S : Finset (Finset I)} {k : ℕ} {D : Finset I}
    (h : Difference S k D) : D ∈ catalog S k := by
  obtain ⟨s,hs,A,hA,hk,rfl,_⟩ := h
  exact mem_image.mpr ⟨(s,A.toList),mem_product.mpr
    ⟨hs,mem_words (fun _ hi => hA (mem_toList.mp hi)) (by simpa)⟩,by simp⟩

lemma card_catalog {S : Finset (Finset I)} {d : ℕ} (hs : S.card + 1 ≤ 2^d) (k : ℕ) :
    (catalog S k).card ≤ 2^(d*(k+1)) := by
  refine card_image_le.trans ?_
  rw [card_product,pow_mul,pow_succ']
  exact Nat.mul_le_mul (by omega) ((card_words _ _).trans (Nat.pow_le_pow_left hs _))

/-- Each member of the target set needs just one representative. -/
lemma small_preimage {E : Finset J} {W : Finset (Finset I)} {f : J → Finset I}
    (h : W ⊆ E.image f) :
    ∃ F ⊆ E, F.image f = W ∧ F.card ≤ W.card := by
  induction W using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp⟩
  | @insert u W hu ih =>
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (h (mem_insert_self u W))
    obtain ⟨F,hF,hW,hc⟩ := ih ((subset_insert _ _).trans h)
    refine ⟨insert j F,insert_subset hj hF,by rw [image_insert,hW],?_⟩
    rw [card_insert_of_notMem hu]
    exact (card_insert_le ..).trans (Nat.succ_le_succ hc)

end LogRank.MixedAnd
