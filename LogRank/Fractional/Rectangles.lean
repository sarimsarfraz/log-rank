module
public import LogRank.Fractional.Linear

/-!
# Deterministic reconstruction from two families of rectangles

One family partitions rows by their membership pattern. Its rectangles
give at most rt basis rows on the union of all visible columns. A second
family tests a proposed row relation on any desired column. The test
uses a column basis selected before exposing the first family.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Matrix
open scoped Classical

structure Rectangles (Ω X Y : Type) where
  left : Ω → Finset X
  right : Ω → Finset Y

namespace Rectangles
variable {X Y Ω : Type} {K : Type*} [Field K] (D : Rectangles Ω X Y)
  (M : Matrix X Y K) {r n t : ℕ}

def Bounded (r : ℕ) : Prop := ∀ w, rankOn M (D.left w) (D.right w) ≤ r

def rows (v : Fin n → Ω) : Finset X := univ.biUnion (fun j => D.left (v j))

def pattern (u : Fin t → Ω) (x : X) : Finset (Fin t) :=
  univ.filter fun j => x ∈ D.left (u j)

def observed (u : Fin t → Ω) (P : Finset (Fin t)) : Finset Y :=
  P.biUnion fun j => D.right (u j)

def fiber [Fintype X] (u : Fin t → Ω) (P : Finset (Fin t)) : Finset X :=
  univ.filter fun x => D.pattern u x = P

lemma mem_observed (u : Fin t → Ω) (x : X) (y : Y) :
    y ∈ D.observed u (D.pattern u x) ↔ ∃ i, x ∈ D.left (u i) ∧ y ∈ D.right (u i) := by
  simp [observed,pattern]

variable [Fintype Y]

def columns (v : Fin n → Ω) : Finset Y :=
  univ.filter fun y => ∀ j, y ∈ D.right (v j)

lemma mem_columns (v : Fin n → Ω) (y : Y) :
    y ∈ D.columns v ↔ ∀ j, y ∈ D.right (v j) := by simp [columns]

/-- This selection uses only v and makes no reference to the pattern. -/
def test (v : Fin n → Ω) : Finset Y :=
  (basis_exists Mᵀ (D.columns v) (D.rows v)).choose

lemma test_spans (v : Fin n → Ω) :
    Spans Mᵀ (D.columns v) (D.rows v) (D.test M v) :=
  (basis_exists Mᵀ (D.columns v) (D.rows v)).choose_spec.2.2

lemma test_card (hr : D.Bounded M r) (v : Fin n → Ω) :
    (D.test M v).card ≤ r * n := by
  rw [test, (basis_exists Mᵀ (D.columns v) (D.rows v)).choose_spec.2.1,rankOn_transpose]
  refine (rankOn_cover M (univ : Finset (Fin n)) (fun j => D.left (v j))
    (fun j => D.right (v j)) Subset.rfl ?_).trans ?_
  · exact fun j _ y hy => (D.mem_columns v y).mp hy j
  simpa [mul_comm] using sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => hr (v j))

variable [Fintype X]

omit [Fintype Y] in
lemma visible_rank (hr : D.Bounded M r) (u : Fin t → Ω) (P : Finset (Fin t)) :
    rankOn M (D.fiber u P) (D.observed u P) ≤ r * t := by
  rw [← rankOn_transpose]
  refine (rankOn_cover Mᵀ P (fun j => D.right (u j)) (fun j => D.left (u j))
    Subset.rfl ?_).trans ?_
  · intro j hj x hx
    rw [← (mem_filter.mp hx).2] at hj
    exact (mem_filter.mp hj).2
  simp only [rankOn_transpose]
  refine (sum_le_sum (s := P) fun j _ => hr (u j)).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ ((card_le_univ P).trans_eq (Fintype.card_fin _))

/-- Every row relation on the visible columns extends to every column
provided one can find a test covering its rows and seeing that column. -/
lemma fiber_rank (hr : D.Bounded M r) (u : Fin t → Ω) (P : Finset (Fin t))
    (hw : ∀ S : Finset X, S.card ≤ r*t + 1 → ∀ y : Y,
      ∃ (n : ℕ) (v : Fin n → Ω), S ⊆ D.rows v ∧ y ∈ D.columns v ∧
        D.test M v ⊆ D.observed u P) :
    rankOn M (D.fiber u P) univ ≤ r * t := by
  obtain ⟨I,_,hc,hI⟩ := basis_exists M (D.fiber u P) (D.observed u P)
  have hi := hc.le.trans (D.visible_rank M hr u P)
  suffices Spans M (D.fiber u P) univ I from this.le_card.trans hi
  intro x hx
  obtain ⟨c,hc⟩ := hI x hx
  refine ⟨c,fun y _ => ?_⟩
  obtain ⟨n,v,hs,hy,ht⟩ := hw (insert x I)
    ((card_insert_le _ _).trans (Nat.add_le_add_right hi 1)) y
  exact expand_column M (D.test_spans M v) (hs (mem_insert_self _ _)) hy
    (fun i h => hs (mem_insert_of_mem h)) fun z hz => hc _ (ht hz)

/-- A bad pattern is one for which the visible rank bound fails to
extend across all columns. -/
def Bad (r : ℕ) (u : Fin t → Ω) (x : X) :=
  r * t < rankOn M (D.fiber u (D.pattern u x)) univ

lemma rank_partition (r : ℕ) (u : Fin t → Ω) (S : Finset X) :
    rankOn M S univ ≤ (S.filter (D.Bad M r u)).card + 2^t * (r*t) := by
  let T := S.filter (fun x => ¬ D.Bad M r u x)
  let J := univ.filter fun P : Finset (Fin t) => rankOn M (D.fiber u P) univ ≤ r*t
  have hT : T ⊆ J.biUnion (D.fiber u) := by
    intro x hx
    have he : rankOn M (D.fiber u (D.pattern u x)) univ ≤ r*t :=
      le_of_not_gt (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hJ : J.card ≤ 2^t := by simpa using card_le_univ J
  have hU : S.filter (D.Bad M r u) ∪ T = S := by
    ext x
    simp [T]
    tauto
  refine le_trans (by rw [hU] : rankOn M S univ ≤ rankOn M (S.filter (D.Bad M r u) ∪ T) univ)
    ((rankOn_union M _ _ _).trans (Nat.add_le_add (rankOn_le_card _ _ _) ?_))
  refine (rankOn_cover M J (D.fiber u) (fun _ => univ) hT (fun _ _ => Subset.rfl)).trans ?_
  refine (sum_le_sum (s := J) (g := fun _ => r*t) (fun _ hp => (mem_filter.mp hp).2)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hJ

end Rectangles
end LogRank.Fractional
