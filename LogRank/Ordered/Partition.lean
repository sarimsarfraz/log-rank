module
public import LogRank.Ordered.EquivalenceSpec

/-! Disjoint one-leaves and paths using just the heights 0 and 1. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}


open Switching
variable {f : X → Y → Bool}

private theorem leaves (h : Protocol f n) :
    ∃ (I : Type) (_ : Fintype I) (a : I → X → Bool) (b : I → Y → Bool),
      Fintype.card I ≤ 2^n ∧
        ∀ x y, (∑ i, if a i x && b i y then 1 else 0 : ℕ) = if f x y then 1 else 0 := by
  induction h with
  | leaf v n =>
    refine ⟨Unit, inferInstance, fun _ _ => v, fun _ _ => true, ?_, ?_⟩
    · simpa using (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := n))
    · intro x y
      simp
  | alice q F n _ ih =>
    obtain ⟨I, iI, a, b, hi, h⟩ := ih true
    obtain ⟨J, iJ, a', b', hj, h'⟩ := ih false
    refine ⟨I ⊕ J, inferInstance,
      Sum.elim (fun i x => q x && a i x) (fun j x => !(q x) && a' j x),
      Sum.elim b b', ?_, ?_⟩
    · rw [Fintype.card_sum, pow_succ]
      omega
    · intro x y
      cases he : q x <;> simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, he,
        Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ite_false, sum_const_zero, zero_add, add_zero, h, h']
  | bob q F n _ ih =>
    obtain ⟨I, iI, a, b, hi, h⟩ := ih true
    obtain ⟨J, iJ, a', b', hj, h'⟩ := ih false
    refine ⟨I ⊕ J, inferInstance, Sum.elim a a',
      Sum.elim (fun i y => q y && b i y) (fun j y => !(q y) && b' j y),
      ?_, ?_⟩
    · rw [Fintype.card_sum, pow_succ]
      omega
    · intro x y
      cases he : q y <;> simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, he,
        Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.false_eq_true, ite_false, sum_const_zero, zero_add, add_zero, h, h']

theorem partition (h : Protocol f n) :
    ∃ m : ℕ, m ≤ 2^n ∧ DisjointOnes f m := by
  obtain ⟨I, iI, a, b, hi, he⟩ := leaves h
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, hi,
    fun i => if h : i < Fintype.card I then a (e ⟨i,h⟩) else fun _ => false,
    fun i => if h : i < Fintype.card I then b (e ⟨i,h⟩) else fun _ => false, ?_⟩
  intro x y
  rw [← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (he x y)
  apply Fintype.sum_equiv e
  intro i
  simp [i.isLt]

theorem DisjointOnes.realization (h : DisjointOnes f m) (hm : m ≤ 2^n) :
    Realization f 2 (n+3) := by
  obtain ⟨a,b,he⟩ := h
  let u : ℕ → X → Y → ℕ := fun j x y => ∑ i ∈ range j, if a i x && b i y then 1 else 0
  let s : ℕ → X → Y → ℝ := fun j x y => ↑(u j x y)
  refine ⟨m, 1, s, ?_, ?_, ?_, ?_, ?_⟩
  · have hp : 0 < 2^n := by positivity
    have hd : Nat.clog 2 (2+m) ≤ n+2 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_add]
      omega
    omega
  · intro x y
    simp [s, u]
  · intro i _
    have hs : (fun x y => s (i+1) x y - s i x y) =
        fun x y => if a i x && b i y then (1:ℝ) else 0 := by
      funext x y
      unfold s u
      rw [sum_range_succ, Nat.cast_add, add_sub_cancel_left]
      split <;> simp
    rw [hs]
    exact .alice (a i) (fun v _ y => if v && b i y then (1:ℝ) else 0) 0
      (fun v => .leaf (fun y => if v && b i y then (1:ℝ) else 0) 0)
  · intro x y
    suffices ((Icc 0 m).image fun i => s i x y) ⊆ ({0,1} : Finset ℝ) by
      exact (card_le_card this).trans (by simp)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hle : u i x y ≤ u m x y :=
      sum_le_sum_of_subset (range_mono (mem_Icc.mp hi).2)
    have hu : u m x y ≤ 1 := by
      unfold u
      rw [he]
      split <;> decide
    have : u i x y = 0 ∨ u i x y = 1 := by omega
    rcases this with hh | hh <;> simp [s, hh]
  · intro x y
    unfold s u bit
    rw [he]
    split <;> simp

end LogRank.Ordered
