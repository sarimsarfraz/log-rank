module

public import LogRank.Parent.Rows

/-! Transfer lists designed for independent draws to a sum-preserving
coupling. Only the miss probability is needed, so we test the second
moment directly against the miss event. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Parent

variable {A I R : Type} [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
variable {ν : A → ℝ} {q : (I → A) → ℝ} {N D m : ℕ} {B : ℝ}

/-- View the independent list guarantee on a table with a designated entry. -/
lemma table_lists [Fintype R] [DecidableEq R] (h : ListsAt ν N D)
    (hN : Fintype.card R * Fintype.card I = N) (r : R) (i : I) :
    ∃ L : A → Finset A, (∀ a, (L a).card ≤ (2 * N) ^ D) ∧
      avg (tableLaw ν) (fun T => mark (T r i ∉ L (total T))) ≤ 1 / 16 := by
  obtain ⟨L, hL, hP⟩ := h (R × I) (by rw [Fintype.card_prod, hN]) (r, i)
  refine ⟨L, hL, ?_⟩
  have he : ∀ f : R × I → A, tableLaw ν (Equiv.curry R I A f) = iid ν f := by
    intro f
    unfold tableLaw iid
    rw [Fintype.prod_prod_type]
    rfl
  rw [← avg_equiv _ _ _ he]
  refine le_trans (le_of_eq ?_) hP
  apply sum_congr rfl
  intro f _
  have ht : total (Equiv.curry R I A f) = ∑ j, f j := by
    rw [Fintype.sum_prod_type]
    rfl
  change iid ν f * mark (f (r, i) ∉ L (total (Equiv.curry R I A f))) = _
  rw [ht]
  by_cases hf : f (r, i) ∈ L (∑ j, f j) <;> simp [hf]

/-- A tuple of law `q` can be hidden at arbitrary positions. A test using
only the sum and the designated value is unchanged by moving its positions.
This permits averaging the candidate row densities. -/
lemma padded_miss (hν : IsLaw ν) (hq : IsLaw q) (hB : 0 ≤ B)
    (hd : ∀ y, q y ≤ B * iid ν y) (i : I) (hc : ∀ a, coord q i a ≤ 2 * ν a)
    (hm : 0 < (m : ℝ)) (hsize : 16 * B ^ 2 ≤ (m : ℝ))
    (L : A → Finset A)
    (hL : avg (tableLaw ν) (fun T : Option (Fin m) → I → A =>
      mark (T none i ∉ L (total T))) ≤ 1 / 16)
    (s : I → Option (Fin m)) :
    avg q (fun y => avg (tableLaw ν) (fun T =>
      mark (y i ∉ L (total (hide s y T))))) ≤ 1 / 2 := by
  let d := density q (iid ν)
  apply random_row_le hν d i (density_bounds (law_iid hν) hq hB hd)
    (rowMean_le hν hq hd i hc) hm hsize (fun T => T none i ∉ L (total T)) hL
  intro r
  calc
    _ = avg (tableLaw ν) (fun T => d (read (placement i r) T) *
          mark (read (placement i r) T i ∉ L (total T))) := by
      simp only [read_placement, repl_at]
    _ = avg (tableLaw ν) (fun T => d (read s T) * mark (read s T i ∉ L (total T))) :=
      avg_read_move ν (placement i r) s (fun x a => d x * mark (x i ∉ L a))
    _ = _ := by
      rw [avg_density hq hd,
        ← avg_hide_bias hν s d (fun T => mark (read s T i ∉ L (total T)))]
      simp only [read_hide, d]

/-- Change from output padding to input padding using equality of sums.
There is no independence assumption between the two tuples. -/
lemma coupled_miss (hν : IsLaw ν) {μ : (I → A) → (I → A) → ℝ}
    (hμ : IsLaw (joint μ))
    (hsum : ∀ x y, μ x y ≠ 0 → ∑ i, x i = ∑ i, y i)
    (hB : 0 ≤ B) (hd : ∀ y, right μ y ≤ B * iid ν y)
    (i : I) (hc : ∀ a, coord (right μ) i a ≤ 2 * ν a)
    (hm : 0 < (m : ℝ)) (hsize : 16 * B ^ 2 ≤ (m : ℝ))
    (L : A → Finset A)
    (hL : avg (tableLaw ν) (fun T : Option (Fin m) → I → A =>
      mark (T none i ∉ L (total T))) ≤ 1 / 16)
    (s : I → Option (Fin m)) :
    avg (joint μ) (fun w => avg (tableLaw ν) (fun T =>
      mark (w.2 i ∉ L (total (hide s w.1 T))))) ≤ 1 / 2 := by
  have h := padded_miss hν (law_right hμ) hB hd i hc hm hsize L hL s
  rw [← avg_right] at h
  refine le_trans (le_of_eq (avg_congr ?_)) h
  intro w hw
  apply avg_ext
  intro T
  rw [total_hide_eq s w.1 w.2 T (hsum _ _ hw)]

end LogRank.Parent
