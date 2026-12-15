module
public import LogRank.MixedAnd.Gates.Orientation

/-!
# One-sided sensitivity of disjoint unions

At a negative input, label each sensitive block by the gate it reaches.
If two labels are distinct, their union must destroy at least one of
the two gates. Charge this destruction at the corresponding positive
input, retaining only the fresh coordinates of the other block.
-/

@[expose] public section
noncomputable section
namespace LogRank.Gates
open Finset
open scoped Classical

variable {I A J : Type} [DecidableEq I] {f g : Cube I → Bool} {x y : Cube I}
  {K K' : Finset A} {L L' : A → Finset I} {w : A → ℝ} {S : Finset I}
  {b c : ℕ} {v : Bool}

lemma flip_union (x : Cube I) (S T : Finset I) :
    flip (flip x S) (T \ S) = flip x (S ∪ T) := by
  funext i
  by_cases hs : i ∈ S <;> simp [flip,hs]

lemma Packing.shrink (h : Packing f x K L w) (hk : K' ⊆ K)
    (hl : ∀ a ∈ K', L' a ⊆ L a) (ha : ∀ a ∈ K', g (flip y (L' a)) ≠ g y) :
    Packing g y K' L' w := by
  refine ⟨fun a h' => h.nonneg a (hk h'),fun i => ?_,ha⟩
  refine le_trans ?_ (h.through i)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h.nonneg a (mem_filter.mp ha).1
  intro a ha
  obtain ⟨ha,hi⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hk ha,hl _ ha hi⟩

lemma Packing.hit (h : Packing f x K L w) (hs : ∀ a ∈ K, ∃ i ∈ S, i ∈ L a) :
    (∑ a ∈ K, w a) ≤ (S.card : ℝ) := by
  have h' : (∑ i ∈ S, ∑ a ∈ K with i ∈ L a, w a) ≤ S.card :=
    (sum_le_sum (fun i _ => h.through i)).trans_eq (by simp)
  refine le_trans ?_ h'
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨i,hi,hl⟩ := hs a ha
  refine le_trans ?_ (single_le_sum (f := fun j => if j ∈ L a then w a else 0) ?_ hi)
  · rw [ite_eq_left hl]
  intro j _
  split
  · exact h.nonneg _ ha
  exact le_rfl

lemma Bound.weaken (h : Bound f v b) (hc : b ≤ c) : Bound f v c :=
  fun z hz A K L w hp => (h z hz A K L w hp).trans (Nat.cast_le.mpr hc)

lemma Bound.complement (h : Bound f v b) : Bound (fun z => !(f z)) (!v) b := by
  intro z hz A K L w hp
  have he : f z = v := by simpa using hz
  refine h z he A K L w (hp.shrink Subset.rfl (fun _ _ => Subset.rfl) ?_)
  exact fun a ha hh => hp.active a ha (congrArg Bool.not hh)

lemma Bound.fresh (h : Bound f true b) : Fresh f b :=
  fun _ _ _ hz A K L w hp _ => h _ hz A K L w hp

namespace DisjointOr

variable {T : Finset J} {G : J → Cube I → Bool}

lemma positive (h : DisjointOr f T G) (hb : ∀ j ∈ T, Bound (G j) true b) :
    Bound f true b := by
  intro x hx A K L w hp
  obtain ⟨j,hj,hg⟩ := (h x).1.mp hx
  refine hb j hj x hg A K L w (hp.shrink Subset.rfl (fun _ _ => Subset.rfl) ?_)
  exact fun a ha he => hp.active _ ha (((h _).1.mpr ⟨j,hj,he.trans hg⟩).trans hx.symm)

lemma negative_fresh (h : DisjointOr f T G) (hb : ∀ j ∈ T, Bound (G j) false b)
    (hc : ∀ j ∈ T, Fresh (G j) c) : Bound f false (b+2*c) := by
  intro x hx A K L w hp
  have h0 (j) (hj : j ∈ T) : G j x = false := by
    by_contra! hn
    have ht : G j x = true := by cases he : G j x <;> simp_all only
    exact Bool.false_ne_true (hx.symm.trans ((h x).1.mpr ⟨j,hj,ht⟩))
  have hex (a) (ha : a ∈ K) : ∃ j ∈ T, G j (flip x (L a)) = true := by
    refine (h _).1.mp ?_
    have hn := hp.active a ha
    rw [hx] at hn
    exact Bool.eq_true_of_not_eq_false hn
  rcases K.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
    positivity
  have : Nonempty J := ⟨(hex a ha).choose⟩
  choose! j hj hj' using hex
  let same (a a' : A) := j a = j a'
  let out (a a' : A) := G (j a) (flip x (L a ∪ L a')) = false
  refine orientation hp.nonneg same out ?_ ?_ ?_
  · intro a ha t ht
    by_cases ho : out a t
    · exact .inr (.inl ho)
    by_cases ho' : out t a
    · exact .inr (.inr ho')
    unfold out at ho ho'
    rw [union_comm] at ho'
    exact .inl ((h _).2 _ (hj a ha) _ (hj t ht)
      (Bool.eq_true_of_not_eq_false ho) (Bool.eq_true_of_not_eq_false ho'))
  · intro a ha
    refine hb _ (hj a ha) x (h0 _ (hj a ha)) _ _ L w
      (hp.shrink (filter_subset ..) (fun _ _ => Subset.rfl) ?_)
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    change j a = j t at he
    rw [he,hj' t ht,h0 _ (hj t ht)]
    decide
  intro a ha
  let : DecidablePred (out a) := fun _ => Classical.propDecidable _
  refine hc _ (hj a ha) x (L a) (h0 _ (hj a ha)) (hj' a ha) _ _
    (fun t => L t \ L a) w (hp.shrink (filter_subset ..) (fun _ _ => sdiff_subset) ?_) ?_
  · intro t ht
    have ho : out a t := (mem_filter.mp ht).2
    unfold out at ho
    rw [flip_union,ho,hj' a ha]
    decide
  exact fun _ _ => disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'

lemma negative (h : DisjointOr f T G) (hb : ∀ j ∈ T, Bound (G j) false b)
    (hc : ∀ j ∈ T, Bound (G j) true c) : Bound f false (b+2*c) :=
  h.negative_fresh hb (fun j hj => (hc j hj).fresh)

end DisjointOr
end LogRank.Gates
