module

public import LogRank.Inventory.Polynomial

/-! The exponents 0, 1 and 2 occurring in a product of two squarefree
monomials are distinct modulo four. Thus each coefficient corresponds
to a single union and intersection. The first edge determines the second
and is a subset of the union. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Inventory

abbrev EdgePair (V : Type) := Finset V × Finset V

variable {V : Type} [DecidableEq V] {S : Finset (Finset V)}
  {e f : EdgePair V} {D : ℕ}

def incidence (E : Finset V) (v : V) : ZMod 4 := if v ∈ E then 1 else 0

lemma injective_incidence : Function.Injective (incidence (V := V)) := by
  intro E F h
  ext v
  have he := congrFun h v
  by_cases hx : v ∈ E <;> by_cases hy : v ∈ F <;> simp [incidence, hx, hy] at he ⊢ <;> revert he <;> decide

def code (e : EdgePair V) := incidence e.1 + incidence e.2

def pool (S : Finset (Finset V)) (z : V → ZMod 4) :=
  (S ×ˢ S).filter fun e => code e = z

def partitions (S : Finset (Finset V)) (J : Finset V) :=
  (S ×ˢ S).filter fun e => Disjoint e.1 e.2 ∧ e.1 ∪ e.2 = J

def Good (P : Finset V → Prop) (e : EdgePair V) : Prop :=
  Disjoint e.1 e.2 ∧ P (e.1 ∪ e.2)

@[simp] lemma mem_pool {z : V → ZMod 4} : e ∈ pool S z ↔ e ∈ S ×ˢ S ∧ code e = z :=
  mem_filter

@[simp] lemma mem_partitions {J : Finset V} :
    e ∈ partitions S J ↔ e ∈ S ×ˢ S ∧ Disjoint e.1 e.2 ∧ e.1 ∪ e.2 = J := mem_filter

lemma code_union (h : code e = code f) : e.1 ∪ e.2 = f.1 ∪ f.2 := by
  ext v
  have he := congrFun h v
  by_cases ha : v ∈ e.1 <;> by_cases hb : v ∈ e.2 <;>
    by_cases hc : v ∈ f.1 <;> by_cases hd : v ∈ f.2 <;>
    simp [code, incidence, ha, hb, hc, hd] at he ⊢ <;> revert he <;> decide

lemma code_disjoint (he : Disjoint e.1 e.2) : code e = incidence (e.1 ∪ e.2) := by
  funext v
  by_cases ha : v ∈ e.1
  · simp [code, incidence, ha, disjoint_left.mp he ha]
  simp [code, incidence, ha]

lemma disjoint_of_code (h : code e = code f) (hd : Disjoint f.1 f.2) :
    Disjoint e.1 e.2 := by
  have hu := code_union h
  rw [code_disjoint hd, ← hu] at h
  refine disjoint_left.mpr fun v ha hb => ?_
  have hv := congrFun h v
  simp [code, incidence, ha, hb] at hv
  revert hv
  decide

lemma good_congr (P : Finset V → Prop) (h : code e = code f) : Good P e ↔ Good P f := by
  rw [Good, Good, code_union h]
  exact and_congr_left' ⟨disjoint_of_code h.symm, disjoint_of_code h⟩

lemma pool_eq_partitions (S : Finset (Finset V)) (hd : Disjoint e.1 e.2) :
    pool S (code e) = partitions S (e.1 ∪ e.2) := by
  ext f
  rw [mem_pool, mem_partitions]
  exact and_congr_right' ⟨fun h => ⟨disjoint_of_code h hd, code_union h⟩,
    fun h => by rw [code_disjoint h.1, code_disjoint hd, h.2]⟩

lemma code_left_injective (h : code e = code f) (he : e.1 = f.1) : e = f := by
  unfold code at h
  rw [he] at h
  exact Prod.ext he (injective_incidence (add_left_cancel h))

lemma pool_card (hs : ∀ E ∈ S, E.card ≤ D) (z : V → ZMod 4) :
    (pool S z).card ≤ 2 ^ (2 * D) := by
  rcases (pool S z).eq_empty_or_nonempty with h|⟨e, he⟩
  · simp [h]
  obtain ⟨he', h⟩ := mem_pool.mp he
  obtain ⟨ha, hb⟩ := mem_product.mp he'
  have hu : (e.1 ∪ e.2).card ≤ 2 * D :=
    (card_union_le _ _).trans ((add_le_add (hs _ ha) (hs _ hb)).trans_eq (two_mul _).symm)
  calc
    _ ≤ (e.1 ∪ e.2).powerset.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro f hf
        apply mem_powerset.mpr
        rw [← code_union ((mem_pool.mp hf).2.trans h.symm)]
        exact subset_union_left
      intro f hf g hg heq
      exact code_left_injective ((mem_pool.mp hf).2.trans (mem_pool.mp hg).2.symm) heq
    _ ≤ _ := by rw [card_powerset]; gcongr

lemma partitions_card (hs : ∀ E ∈ S, E.card ≤ D) (J : Finset V) :
    (partitions S J).card ≤ 2 ^ (2 * D) := by
  rcases (partitions S J).eq_empty_or_nonempty with h|⟨e, he⟩
  · simp [h]
  obtain ⟨_, hd, rfl⟩ := mem_partitions.mp he
  rw [← pool_eq_partitions S hd]
  exact pool_card hs _

end LogRank.Inventory
