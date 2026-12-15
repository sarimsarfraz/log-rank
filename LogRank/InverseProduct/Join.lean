module
public import LogRank.InverseProduct.Order

/-! A Boolean cube representing meets and joins of idempotents. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Monoid S] [StarMul S] [IsInverse S] [Fintype S]


instance : OrderTop (Idem S) where
  top := ⟨1,one_mul _⟩
  le_top a := le_iff.mpr (mul_one a.val)

omit [Fintype S] in
@[simp] lemma top_val : (⊤ : Idem S).val = 1 := rfl

/-- Coordinate d is missing whenever d is an upper bound. -/
def key (a : Idem S) : Finset (Idem S) := univ.filter fun d => ¬ a ≤ d

def meet (Z : Finset (Idem S)) : Idem S := Zᶜ.inf id

lemma mem_key {a b : Idem S} : b ∈ key a ↔ ¬ a ≤ b := by simp [key]

lemma key_iff {Z : Finset (Idem S)} {a : Idem S} :
    key a ⊆ Z ↔ a ≤ meet Z := by
  rw [meet,Finset.le_inf_iff]
  constructor
  · intro h b hb
    by_contra hn
    exact mem_compl.mp hb (h (mem_key.mpr hn))
  intro h b hb
  by_contra hn
  exact mem_key.mp hb (h b (mem_compl.mpr hn))

lemma meet_mono {Z W : Finset (Idem S)} (h : Z ⊆ W) : meet Z ≤ meet W :=
  key_iff.mp ((key_iff.mpr le_rfl).trans h)

@[simp] lemma meet_key (a : Idem S) : meet (key a) = a := by
  refine le_antisymm ?_ (key_iff.mp Subset.rfl)
  exact Finset.inf_le (mem_compl.mpr (by simp [mem_key] : a ∉ key a))

lemma meet_inter (Z W : Finset (Idem S)) : meet (Z ∩ W) = meet Z ⊓ meet W := by
  apply le_antisymm
  · exact _root_.le_inf (meet_mono inter_subset_left) (meet_mono inter_subset_right)
  exact key_iff.mp (subset_inter (key_iff.mpr inf_le_left) (key_iff.mpr inf_le_right))

def join (U : Finset (Idem S)) : Idem S := meet (U.biUnion key)

lemma le_join {U : Finset (Idem S)} {a : Idem S} (ha : a ∈ U) : a ≤ join U :=
  key_iff.mp (fun _ hb => mem_biUnion.mpr ⟨a,ha,hb⟩)

lemma join_le {U : Finset (Idem S)} {d : Idem S} (h : ∀ a ∈ U, a ≤ d) :
    join U ≤ d := by
  refine Finset.inf_le (mem_compl.mpr ?_)
  intro hd
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hd
  exact mem_key.mp he (h a ha)

lemma join_map_eq {x y : S} {U : Finset (Idem S)}
    (hx : join U ≤ src x) (hy : join U ≤ src y)
    (he : ∀ a ∈ U, push x a = push y a) :
    push x (join U) = push y (join U) := by
  suffices ∀ x y : S, join U ≤ src x → (∀ a ∈ U, push x a = push y a) →
      push x (join U) ≤ push y (join U) from
    le_antisymm (this x y hx he) (this y x hy fun a ha => (he a ha).symm)
  intro u v hu huv
  apply (push_le_iff u hu _).mpr
  apply join_le
  intro a ha
  apply (push_le_iff u ((le_join ha).trans hu) _).mp
  rw [huv a ha]
  exact push_mono v (le_join ha)

omit [Fintype S] in
lemma sandwich (x y : S) : x * (src x ⊓ dst y).val * y = x*y := by
  rw [inf_val,src_val,dst_val,← mul_assoc,regular_left,mul_assoc,regular]

end LogRank.InverseProduct
