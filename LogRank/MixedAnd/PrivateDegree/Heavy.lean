module
public import LogRank.MixedAnd.PrivateDegree.Rank

/-!
# Hitting high-weight labels

Charge each product rank to every coordinate in its label union.
A coordinate receiving at least one part in 2d of the mass goes into
the public set. If an active test avoids this set, its witnesses
force a drop of at least one quarter on a row or a column projection.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree.Tests
open Finset Fractional
open scoped Classical

variable {I A X Y : Type} [Fintype I] (D : Tests I A X Y)
  {U U' : Finset X} {V V' : Finset Y} {s d : ℕ}

def charge (U : Finset X) (V : Finset Y) (s : ℕ) (i : I) :=
  ∑ B ∈ D.groups s, if i ∈ B.biUnion D.L then D.wt U V B else 0

def heavy (U : Finset X) (V : Finset Y) (s d : ℕ) :=
  univ.filter fun i => D.mass U V s ≤ 2*d*D.charge U V s i

lemma combine (hd : ∀ a ∈ D.K, (D.L a).card ≤ d) (U : Finset X) (V : Finset Y) (s : ℕ) :
    (∑ i, D.charge U V s i) ≤ s*d*D.mass U V s := by
  unfold charge mass
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun B hb => ?_
  obtain ⟨hk,hc,_⟩ := D.groups_spec hb
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  refine Nat.mul_le_mul_right _ (card_biUnion_le.trans ?_)
  rw [← hc,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ ha => hd _ (hk ha)

lemma card_heavy (hd : ∀ a ∈ D.K, (D.L a).card ≤ d) (hm : 0 < D.mass U V s) :
    (D.heavy U V s d).card ≤ allowance s d := by
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [← smul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ i ∈ D.heavy U V s d, 2*d*D.charge U V s i :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, 2*d*D.charge U V s i := sum_le_sum_of_subset (subset_univ _)
    _ ≤ 2*d*(s*d*D.mass U V s) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (D.combine hd U V s)
    _ = allowance s d * D.mass U V s := by unfold allowance; ring

lemma light {a : A} (ha : a ∈ D.K) (hd : (D.L a).card ≤ d)
    (hl : Disjoint (D.L a) (D.heavy U V s d)) :
    2*(∑ i ∈ D.L a, D.charge U V s i) < D.mass U V s := by
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  rw [← Nat.mul_assoc,mul_comm d 2,mul_sum]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (D.mass U V s) hd)
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  refine sum_lt_sum_of_nonempty (D.pos a ha) fun i hi => ?_
  exact lt_of_not_ge fun h => disjoint_left.mp hl hi (mem_filter.mpr ⟨mem_univ _,h⟩)

omit [Fintype I] in
lemma meets {a : A} {B : Finset A} {x : X} {y : Y} (hm : D.Matching U V s)
    (hx : x ∈ U) (hy : y ∈ V) (ha : a ∈ D.K) (hact : D.g a x y ≠ 0)
    (hb : B ∈ D.groups s) (hp : D.product B x y ≠ 0) :
    ∃ i ∈ D.L a, i ∈ B.biUnion D.L := by
  obtain ⟨hk,hc,hsep⟩ := D.groups_spec hb
  by_contra! h
  have hn : a ∉ B := by
    obtain ⟨i,hi⟩ := D.pos a ha
    exact fun ha' => h _ hi (mem_biUnion.mpr ⟨a,ha',hi⟩)
  have hs : Separated D.L (insert a B) := by
    refine hsep.add fun j hj => disjoint_left.mpr fun i hi hi' => ?_
    exact h i hi (mem_biUnion.mpr ⟨j,hj,hi'⟩)
  have ht := hm _ hx _ hy _ (insert_subset ha hk) hs (by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hact
    exact prod_ne_zero_iff.mp hp _ hj)
  rw [card_insert_of_notMem hn,hc] at ht
  omega

omit [Fintype I] in
lemma intersection {a : A} (hm : D.Matching U V s) (hu : U' ⊆ U) (hv : V' ⊆ V)
    (ha : a ∈ D.K) (hact : ∀ x ∈ U', ∀ y ∈ V', D.g a x y ≠ 0) :
    D.mass U' V' s ≤ ∑ i ∈ D.L a, D.charge U V s i := by
  unfold mass charge
  rw [sum_comm (s := D.L a)]
  refine sum_le_sum fun B hb => ?_
  by_cases hw : D.wt U' V' B = 0
  · exact hw.le.trans (Nat.zero_le _)
  have hp := mt (MixedAnd.rank_zero_iff (D.product B) U' V').mpr hw
  push Not at hp
  obtain ⟨x,hx,y,hy,hp⟩ := hp
  obtain ⟨i,hi,h⟩ := D.meets hm (hu hx) (hv hy) ha (hact x hx y hy) hb hp
  refine le_trans ?_ (single_le_sum (f := fun i => if i ∈ B.biUnion D.L then D.wt U V B else 0)
    (fun _ _ => Nat.zero_le _) hi)
  rw [ite_eq_left h]
  exact rankOn_mono _ hu hv

lemma drop {a : A} (hm : D.Matching U V s) (hu : U' ⊆ U) (hv : V' ⊆ V)
    (ha : a ∈ D.K) (hd : (D.L a).card ≤ d) (hact : ∀ x ∈ U', ∀ y ∈ V', D.g a x y ≠ 0)
    (hl : Disjoint (D.L a) (D.heavy U V s d)) :
    4*D.mass U' V s ≤ 3*D.mass U V s ∨ 4*D.mass U V' s ≤ 3*D.mass U V s := by
  have hi := D.intersection hm hu hv ha hact
  have hc := D.light ha hd hl
  have hs := D.strips (s := s) hu hv
  omega

end LogRank.PrivateDegree.Tests
