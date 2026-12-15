module
public import LogRank.MixedAnd.Main

/-!
# Zero-one coefficients and a free constant term

Converting the output to a sign doubles nonconstant coefficients,
preserving their activation ranks. The additional empty label is
never charged in rank or in a public anchor cover.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset Fractional
open scoped Classical

variable {I X Y A : Type} [DecidableEq I]

private def extra (T : A → Finset I) : Option A → Finset I
  | none => ∅
  | some a => T a

private lemma remove_empty {K : Finset A} {T : A → Finset I} {Z : Finset I} {b : ℕ}
    (h : Covered (insert none (K.image some)) (extra T) Z b) : Covered K T Z b := by
  obtain ⟨U,hu,hc,hz⟩ := h
  let S := K.filter fun a => some a ∈ U
  refine ⟨S,filter_subset ..,le_trans ?_ hc,?_⟩
  · apply card_le_card_of_injOn some (fun _ ha => (mem_filter.mp ha).2)
    exact (Option.some_injective _).injOn
  intro i hi
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp (hz hi)
  cases a with
  | none => simp [extra] at hi
  | some a =>
    have ha' : a ∈ K := by simpa using hu ha
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha',ha⟩,hi⟩

private lemma doubled (P : X → Finset I) (Q : Y → Finset I)
    (U : Finset X) (V : Finset Y) (s : Finset I) (H : X → Y → ℝ) :
    weight P Q U V s (Matrix.of fun x y => 2 * H x y) =
      weight P Q U V s (Matrix.of H) := by
  have he : Matrix.of (fun x y => 2 * H x y) = (2:ℝ) • Matrix.of H := rfl
  rw [he,weight,weight,rankOn,rankOn,Matrix.submatrix_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num))

variable [Fintype I] [Fintype X] [Fintype Y]

/-- The zero-one formulation. The rank of the constant coefficient
does not enter. Unlike the communication cost of the public slices,
the two size parameters are given in logarithmic units. -/
theorem mixed_zero_one
    (K : Finset A) (T : A → Finset I) (H : A → X → Y → ℝ) (H₀ : X → Y → ℝ)
    (P : X → Finset I) (Q : Y → Finset I) (F : Finset I → X → Y → Bool)
    (d e c : ℕ) (hk : K.card + 2 ≤ 2^d)
    (hr : (∑ a ∈ K, weight P Q univ univ (T a) (Matrix.of (H a))) < 2^e)
    (hf : ∀ Z x y, Z ⊆ P x → Z ⊆ Q y → (if F Z x y then (1:ℝ) else 0) =
      H₀ x y + ∑ a ∈ K with T a ⊆ Z, H a x y)
    (hs : ∀ Z, Covered K T Z (2000000 * e * d^6 + 1) → Slice P Q F c Z) :
    Protocol (fun x y => F (P x ∩ Q y) x y)
      (c + 3000000 * e * d^6 + 6000 * e * c * d^3) := by
  let H' : Option A → X → Y → ℝ
    | none, x, y => 2 * H₀ x y - 1
    | some a, x, y => 2 * H a x y
  have hd : 1 ≤ d := by cases d with | zero => simp at hk | succ => omega
  have hn : none ∉ K.image some := by simp
  refine mixed_weighted (insert none (K.image some)) (extra T) H' P Q F d e c hd
    ?_ ?_ ?_ (fun Z hZ => hs Z (remove_empty hZ))
  · rw [card_insert_of_notMem hn,card_image_of_injective _ (Option.some_injective A)]
    exact hk
  · rw [sum_filter,sum_insert hn,sum_image (Option.some_injective A).injOn]
    simp only [extra,H',Finset.not_nonempty_empty,ite_false,zero_add]
    refine lt_of_le_of_lt (sum_le_sum fun a _ => ?_) hr
    change (if (T a).Nonempty then weight P Q univ univ (T a)
      (Matrix.of fun x y => 2 * H a x y) else 0) ≤ _
    split
    · exact (doubled ..).le
    exact Nat.zero_le _
  intro Z x y hp hq
  have h := hf Z x y hp hq
  rw [sum_insert hn,sum_image (Option.some_injective A).injOn]
  simp only [extra,H',empty_subset,ite_true]
  change _ = 2 * H₀ x y - 1 + ∑ a ∈ K, if T a ⊆ Z then 2 * H a x y else 0
  rw [← sum_filter (fun a => T a ⊆ Z) (fun a => 2 * H a x y),← mul_sum]
  unfold sign
  split <;> rename_i he <;> simp [he] at h <;> linarith

end LogRank.MixedAnd
