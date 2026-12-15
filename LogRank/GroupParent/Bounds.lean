module

public import LogRank.GroupParent.Table
public import LogRank.Parent.Positions
public import LogRank.Parent.Rows

/-! Transfer lists designed for independent draws to a sum-preserving
coupling. Only the miss probability is needed, so we test the second
moment directly against the miss event. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupParent

open Parent

variable {A I R M : Type} [Fintype A] [AddCommMonoid M] {key : A → M} [Fintype I] [DecidableEq I]
variable {ν : A → ℝ} {q : (I → A) → ℝ} {N D m : ℕ} {B : ℝ}

/-- View the independent list guarantee on a table with a designated entry. -/
lemma table_lists [Fintype R] [DecidableEq R] (h : KeyLists key ν N ((2 * N) ^ D) (1 / 16))
    (hN : Fintype.card R * Fintype.card I = N) (r : R) (i : I) :
    ∃ L : M → Finset A, (∀ a, (L a).card ≤ (2 * N) ^ D) ∧
      avg (tableLaw ν) (fun T => mark (T r i ∉ L (keyTotal key T))) ≤ 1 / 16 := by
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
  have ht : keyTotal key (Equiv.curry R I A f) = ∑ j, key (f j) := by
    rw [Fintype.sum_prod_type]
    rfl
  change iid ν f * mark (f (r, i) ∉ L (keyTotal key (Equiv.curry R I A f))) = _
  rw [ht]
  by_cases hf : f (r, i) ∈ L (∑ j, key (f j)) <;> simp [hf]

/-- A tuple of law `q` can be hidden at arbitrary positions. A test using
only the sum and the designated value is unchanged by moving its positions.
This permits averaging the candidate row densities. -/
lemma padded_miss (hν : IsLaw ν) (hq : IsLaw q) (hB : 0 ≤ B)
    (hd : ∀ y, q y ≤ B * iid ν y) (i : I) (hc : ∀ a, coord q i a ≤ 2 * ν a)
    (hm : 0 < (m : ℝ)) (hsize : 16 * B ^ 2 ≤ (m : ℝ))
    (L : M → Finset A)
    (hL : avg (tableLaw ν) (fun T : Option (Fin m) → I → A =>
      mark (T none i ∉ L (keyTotal key T))) ≤ 1 / 16)
    (s : I → Option (Fin m)) :
    avg q (fun y => avg (tableLaw ν) (fun T =>
      mark (y i ∉ L (keyTotal key (hide s y T))))) ≤ 1 / 2 := by
  let d := density q (iid ν)
  apply random_row_le hν d i (density_bounds (law_iid hν) hq hB hd)
    (rowMean_le hν hq hd i hc) hm hsize (fun T => T none i ∉ L (keyTotal key T)) hL
  intro r
  calc
    _ = avg (tableLaw ν) (fun T => d (read (placement i r) T) *
          mark (read (placement i r) T i ∉ L (keyTotal key T))) := by
      simp only [read_placement, repl_at]
    _ = avg (tableLaw ν) (fun T => d (read s T) * mark (read s T i ∉ L (keyTotal key T))) :=
      key_avg_read_move key ν (placement i r) s (fun x a => d x * mark (x i ∉ L a))
    _ = _ := by
      rw [avg_density hq hd,
        ← avg_hide_bias hν s d (fun T => mark (read s T i ∉ L (keyTotal key T)))]
      simp only [read_hide, d]

/-- Change from output padding to input padding using equality of sums.
There is no independence assumption between the two tuples. -/
lemma coupled_miss (hν : IsLaw ν) {μ : (I → A) → (I → A) → ℝ}
    (hμ : IsLaw (joint μ))
    (hsum : ∀ x y, μ x y ≠ 0 → ∑ i, key (x i) = ∑ i, key (y i))
    (hB : 0 ≤ B) (hd : ∀ y, right μ y ≤ B * iid ν y)
    (i : I) (hc : ∀ a, coord (right μ) i a ≤ 2 * ν a)
    (hm : 0 < (m : ℝ)) (hsize : 16 * B ^ 2 ≤ (m : ℝ))
    (L : M → Finset A)
    (hL : avg (tableLaw ν) (fun T : Option (Fin m) → I → A =>
      mark (T none i ∉ L (keyTotal key T))) ≤ 1 / 16)
    (s : I → Option (Fin m)) :
    avg (joint μ) (fun w => avg (tableLaw ν) (fun T =>
      mark (w.2 i ∉ L (keyTotal key (hide s w.1 T))))) ≤ 1 / 2 := by
  have h := padded_miss hν (law_right hμ) hB hd i hc hm hsize L hL s
  rw [← avg_right] at h
  refine le_trans (le_of_eq (avg_congr ?_)) h
  intro w hw
  apply avg_ext
  intro T
  rw [keyTotal_hide_eq key s w.1 w.2 T (hsum _ _ hw)]

variable [Fintype R] [DecidableEq R] {μ : (I → A) → (I → A) → ℝ} {δ : ℝ} {K : ℕ}

lemma positions_bound (hν : IsLaw ν) (hμ : IsLaw (joint μ))
    (hB : 0 ≤ B) (hx : ∀ x, left μ x ≤ B * iid ν x)
    (i : I) (g : (I → A) → A) (hg : ∀ x y, μ x y ≠ 0 → g x = y i)
    (J : Finset I) (hδ : 0 ≤ δ) (hsize : (Fintype.card R : ℝ) ^ J.card * δ ≤ 1 / 4)
    (hh : Hard μ i J δ) (r₀ : R) (L : M → Finset A) (hcard : ∀ a, (L a).card ≤ K)
    (hmiss : ∀ s : I → R, avg (joint μ) (fun w => avg (tableLaw ν) (fun T =>
      mark (w.2 i ∉ L (keyTotal key (hide s w.1 T))))) ≤ 1 / 2) :
    (Fintype.card R : ℝ) ^ J.card * (1 / 4) ≤ B * K := by
  have hcnt : (Fintype.card (J → R) : ℝ) = (Fintype.card R : ℝ) ^ J.card := by
    simp only [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
  rw [← hcnt] at hsize ⊢
  apply decode_bound (law_experiment hμ hν) (law_table hν)
    (fun u e => hide (pos r₀ J u) e.1.1 e.2)
    (fun T => L (keyTotal key T)) (fun T u => g (read (pos r₀ J u) T))
    hB (fun u => hidden_dom hν hx (pos r₀ J u)) (fun T => hcard (keyTotal key T)) hδ hsize
  · intro u
    rw [avg_experiment]
    refine le_trans (le_of_eq (avg_congr ?_)) (hmiss (pos r₀ J u))
    intro w hw
    apply avg_ext
    intro T
    rw [read_hide, hg _ _ hw]
  · intro u v hv
    exact collision_le hν i g hg J hh _ _ (pos_sep r₀ J hv)

end LogRank.GroupParent
