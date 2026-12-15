module

public import LogRank.MixedSampling.Budget
public import LogRank.MixedSampling.Greedy

/-!
# Obstruction to a long sequence of smooth adaptive draws
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

variable {I : Type} [DecidableEq I]

/-- The coordinates appearing at least q times. The explicit restriction to
the observed union also makes the definition work over an infinite type. -/
def hot (L : List (Finset I)) (q : ℕ) : Finset I :=
  (L.toFinset.biUnion id).filter fun i => q ≤ freq L i

theorem hot_subset (L : List (Finset I)) (q : ℕ) : hot L q ⊆ L.toFinset.biUnion id :=
  filter_subset _ _

theorem get_subset (L : List (Finset I)) (j : Fin L.length) : L.get j ⊆ L.toFinset.biUnion id :=
  fun _ h => mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.get_mem L j),h⟩

theorem avoids_hot {S : Finset (Finset I)} {L : List (Finset I)} {q : ℕ}
    (hL : ∀ A ∈ L, A ∈ S) (hp : potential S L < 2^q) {D : Finset I} (hD : D ∈ seeds S) :
    ¬ D ⊆ hot L q := by
  intro h
  obtain ⟨i,hi⟩ := (evolve_difference hD L hL).nonempty
  have hq : q ≤ freq L i := (mem_filter.mp (h (evolve_subset D L hi))).2
  rw [freq_evolve hi] at hq
  exact hp.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hq).trans
    (single_le_sum (f := weight L) (fun _ _ => Nat.zero_le _) hD))

theorem hot_value {S : Finset (Finset I)} {L : List (Finset I)} {q : ℕ}
    (hL : ∀ A ∈ L, A ∈ S) (hp : potential S L < 2^q)
    (c : Finset I → ℝ) (b : ℝ) {A : Finset I} (hA : A ∈ insert ∅ S) :
    value S c b (hot L q ∪ A) = value S c b A := by
  have h (U : Finset I) (hU : U ∈ S) : U ⊆ hot L q ∪ A ↔ U ⊆ A := by
    refine ⟨fun hu => ?_, fun hs => hs.trans subset_union_right⟩
    by_contra hn
    have he := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hn)
    apply avoids_hot hL hp (mem_seed hU hA he)
    intro i hi
    obtain ⟨hi,ha⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (hu hi)).resolve_right ha
  unfold value
  rw [filter_congr h]

theorem cold_freq (L : List (Finset I)) (q : ℕ) (i : I) :
    (univ.filter fun j : Fin L.length => i ∈ L.get j \ hot L q).card ≤ q := by
  by_cases h : q ≤ freq L i
  · have hn (j : Fin L.length) : i ∉ L.get j \ hot L q := by
      intro hi
      obtain ⟨hi,he⟩ := mem_sdiff.mp hi
      exact he (mem_filter.mpr ⟨get_subset L j hi,h⟩)
    simp only [hn]
    simp
  · refine le_trans ?_ (le_of_not_ge h)
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hj).2).1⟩

theorem list_impossible {S : Finset (Finset I)} {d : ℕ} (hd : 1 ≤ d) (hS : S.card ≤ 2^d)
    (L : List (Finset I)) (hl : L.length = t d) (hL : ∀ A ∈ L, A ∈ S)
    (hp : potential S L < 2^(quota d))
    (c : Finset I → ℝ) (b : ℝ)
    (hv : ∀ Z ⊆ L.toFinset.biUnion id, value S c b Z = 0 ∨ value S c b Z = 1)
    (hf : ∀ A ∈ L, value S c b A ≠ value S c b ∅) : False := by
  have ht : 0 < L.length := by rw [hl]; unfold t M; positivity
  have : Nonempty (Fin L.length) := Fin.pos_iff_nonempty.mp ht
  let Z := hot L (quota d)
  let B (j : Fin L.length) := L.get j \ Z
  have he : value S c b Z = value S c b ∅ := by
    simpa [Z] using hot_value hL hp c b (A := ∅) (mem_insert_self ..)
  have hs (j : Fin L.length) : value S c b (Z ∪ B j) ≠ value S c b Z := by
    have hj := List.get_mem L j
    have heq : Z ∪ B j = Z ∪ L.get j := by ext; simp [B]
    rw [heq,he,hot_value hL hp c b (mem_insert_of_mem (hL _ hj))]
    exact hf _ hj
  have hm : 4 * (d^2+1) * quota d ≤ Fintype.card (Fin L.length) := by
    rw [Fintype.card_fin,hl]
    exact quota_bound hd
  exact (Nat.not_succ_le_self (d^2)) (sensitive S c b Z _ B hS (hot_subset ..)
    (fun j => sdiff_subset.trans (get_subset L j)) hv hs (cold_freq L _) hm)

/-- The path may choose its final coefficients only after all its adaptive
steps. Booleanity is required only on subsets of the observed union. -/
theorem obstruction : Obstruction := by
  intro I _ _ d r hd hr S hs Good h0 hc hv
  have hS := hs.trans hr
  obtain ⟨L,hg,hl,hL,he⟩ := greedy_path (S := S) (d := d) hc h0 (t d) (le_refl _)
  have hp := Nat.lt_of_mul_lt_mul_left (he.trans_lt (growth_budget hd hS))
  obtain ⟨c,b,hb,hf⟩ := hv L hg hl
  exact list_impossible hd hS L hl hL hp c b hb hf

#print axioms obstruction

end LogRank.MixedSampling
