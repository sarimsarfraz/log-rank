module

public import LogRank.MultiplicativeWalk.Log
public import LogRank.MultiplicativeWalk.EquivalenceSpec
public import LogRank.Ordered.Partition

/-!
# Every protocol gives private multiplicative paths with arbitrary omissions
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Ordered
variable {m : ℕ} {a : ℕ → X → Bool} {b : ℕ → Y → Bool}
  {f : X → Y → Bool}

def onLeaf (a : ℕ → X → Bool) (b : ℕ → Y → Bool) (x : X) (y : Y) (t : ℕ) : ℕ :=
  if a t x && b t y then 1 else 0

def flips (a : ℕ → X → Bool) : Option (Fin m) → X → Bool
  | none => fun _ => true
  | some i => fun x => !(a i x)

def castLeaf (b : ℕ → Y → Bool) (y : Y) (t : ℕ) : Option (Fin m) :=
  if ht : t < m then if b t y then some ⟨t,ht⟩ else none else none

def generators (a : ℕ → X → Bool) : Option (Fin m) → X → ℝ
  | none => fun _ => -1
  | some i => fun x => 2 * (if a i x then 1 else 0)

def leafSpace (a : ℕ → X → Bool) (m : ℕ) :=
  Submodule.span ℝ (Set.range (generators (m := m) a))

lemma product_formula (x : X) (y : Y) {A : Finset ℕ} (ha : A ⊆ range m)
    (hs : ∑ t ∈ range m, onLeaf a b x y t ≤ 1) :
    -(∏ t ∈ A, sign (flips a (castLeaf (m := m) b y t) x)) =
      -1 + 2 * (↑(∑ t ∈ A, onLeaf a b x y t) : ℝ) := by
  have he (t) (ht : t ∈ A) :
      sign (flips a (castLeaf (m := m) b y t) x) = (-1:ℝ) ^ onLeaf a b x y t := by
    unfold castLeaf
    rw [dite_eq_left (mem_range.mp (ha ht))]
    cases hx : a t x <;> cases hy : b t y <;> simp [hx,flips,sign,onLeaf,hy]
  rw [prod_congr rfl he,prod_pow_eq_pow_sum]
  have hu := (sum_le_sum_of_subset ha).trans hs
  have hn : (∑ t ∈ A, onLeaf a b x y t) = 0 ∨ (∑ t ∈ A, onLeaf a b x y t) = 1 := by omega
  rcases hn with hn|hn <;> norm_num [hn]

lemma in_leafSpace {A : Finset ℕ} (ha : A ⊆ range m) (y : Y)
    (hs : ∀ x, ∑ t ∈ range m, onLeaf a b x y t ≤ 1) :
    (fun x => -(∏ t ∈ A, sign (flips a (castLeaf (m := m) b y t) x))) ∈ leafSpace a m := by
  let v (t : ℕ) (x : X) : ℝ := 2 * onLeaf a b x y t
  have hv (t : ℕ) (ht : t ∈ A) : v t ∈ leafSpace a m := by
    cases h : b t y with
    | false =>
      have hz : v t = 0 := by ext x; simp [v,onLeaf,h]
      exact hz.symm ▸ (leafSpace a m).zero_mem
    | true =>
      refine Submodule.subset_span ⟨some ⟨t,mem_range.mp (ha ht)⟩,?_⟩
      ext x
      simp [generators,v,onLeaf,h]
  have hc : generators (m := m) a none ∈ leafSpace a m := Submodule.subset_span ⟨none,rfl⟩
  have he : (fun x => -(∏ t ∈ A, sign (flips a (castLeaf (m := m) b y t) x))) =
      generators (m := m) a none + ∑ t ∈ A, v t := by
    funext x
    simp only [product_formula x y ha (hs x),Pi.add_apply,generators,Finset.sum_apply,
      Nat.cast_sum,Finset.mul_sum,v]
  rw [he]
  exact (leafSpace a m).add_mem hc ((leafSpace a m).sum_mem hv)

lemma cancel_prefix (u : ℕ → Bool) (j : ℕ) :
    (∏ t ∈ range j, sign (u t)) * (∏ t ∈ range j, sign (u t)) = 1 := by
  rw [← prod_mul_distrib]
  simp [sign_cancel]

lemma from_leaves
    (he : ∀ x y, (∑ t ∈ range m, onLeaf a b x y t) = if f x y then 1 else 0) (h : ℕ) :
    Paths (flips (m := m) a) f (leafSpace a m) h := by
  intro y
  let i := castLeaf (m := m) b y
  let u (x : X) (t : ℕ) := flips a (i t) x
  let p (x : X) (A : Finset ℕ) := ∏ t ∈ A, sign (u x t)
  have hs (x) : (∑ t ∈ range m, onLeaf a b x y t) ≤ 1 := by rw [he]; split <;> decide
  have hf (x) : sign (f x y) = -p x (range m) := by
    have hh := product_formula x y Subset.rfl (hs x)
    rw [he x y] at hh
    refine Eq.trans ?_ hh.symm
    cases hx : f x y <;> norm_num [sign]
  let s (j : ℕ) (x : X) := sign (f x y) * p x (range j)
  have hr (j) (hj : j ≤ m) (x) : s j x = -p x (range m \ range j) := by
    unfold s
    rw [hf,show p x (range m) = p x (range m \ range j) * p x (range j)
      from (prod_sdiff (range_mono hj)).symm,neg_mul,mul_assoc]
    rw [show p x (range j) * p x (range j) = 1 from cancel_prefix (u x) j,mul_one]
  refine ⟨m,i,s,false,?_,?_,?_,?_⟩
  · intro x
    simp [s,p]
  · intro x
    rw [hr m le_rfl]
    simp [p,sign]
  · intro j _ x
    simp only [s,p,prod_range_succ,mul_assoc,u]
  intro j hj A ha _
  let T := (range m \ range j) ∪ A
  have ht : T ⊆ range m := union_subset sdiff_subset (ha.trans (range_mono hj))
  convert in_leafSpace ht y hs using 1
  funext x
  rw [hr j hj x]
  change -p x (range m \ range j) * p x A = -p x T
  unfold T p
  rw [prod_union (sdiff_disjoint.mono_right ha),neg_mul]

theorem converse : Converse := by
  intro X Y _ _ f c hp
  obtain ⟨m,hm,a,b,he⟩ := partition hp
  refine ⟨Option (Fin m),inferInstance,flips a,leafSpace a m,?_,?_,from_leaves he⟩
  · simpa using Nat.succ_le_succ hm
  apply (finrank_range_le_card (R := ℝ) (generators (m := m) a)).trans
  simpa using Nat.succ_le_succ hm

#print axioms converse

end LogRank.MultiplicativeWalk
