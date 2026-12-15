module
public import LogRank.Ordered.Refined
public import LogRank.Ordered.Equivalence
public import LogRank.BobRank.Labels

/-! A private weighted dictionary and signed rectangles with bounded running width. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}


variable [Fintype X] [Fintype Y]

theorem dictionary_step {I : Type} [Fintype I] (q : I → X → Bool)
    (i : Y → I) (v : Bool → Y → Z) :
    BobProtocol (fun x y => v (q (i y) x) y) (1 + Nat.clog 2 (Fintype.card I)) := by
  cases isEmpty_or_nonempty Y with
  | inl hY =>
    rw [show (fun x y => v (q (i y) x) y) = fun _ (y : Y) => (isEmptyElim y : Z) from
      funext fun _ => funext fun y => isEmptyElim y]
    exact .leaf _ _
  | inr hY =>
    have : Nonempty I := hY.map i
    apply BobOn.univ
    apply Rank.bob i (Nat.le_pow_clog (by decide) _)
    intro j
    refine ⟨_,.alice (q j) (fun b _ y => v b y) 0 (fun b => .leaf (v b) 0),?_⟩
    intro x _ y hy
    simp only [(mem_filter.mp hy).2]

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def labelSum {I : Type} (q : I → X → Bool) (i : ℕ → Y → I) (z : ℕ → Y → E) :
    ℕ → X → Y → E := fun j x y => ∑ u ∈ range j, if q (i u y) x then z u y else 0

theorem dictionary {I : Type} [Fintype I] (q : I → X → Bool)
    (i : ℕ → Y → I) (z : ℕ → Y → E) (h : VectorHeights (labelSum q i z) m k) :
    BobProtocol (labelSum q i z m) (refined (size m (1+Nat.clog 2 (Fintype.card I))) k) := by
  apply improved_sums _ (by intro x y; simp [labelSum]) h
  intro j _
  simp only [labelSum,sum_range_succ,add_sub_cancel_left]
  exact dictionary_step q (i j) (fun b y => if b then z j y else 0)

/-- Integer weights can be arbitrary, even when many terms cancel. -/
def tally (a : ℕ → X → Bool) (b : ℕ → Y → Bool) (σ : ℕ → ℤ) :
    ℕ → X → Y → ℤ :=
  fun j x y => ∑ u ∈ range j, if a u x && b u y then σ u else 0

theorem signed_rectangles (a : ℕ → X → Bool) (b : ℕ → Y → Bool) (σ : ℕ → ℤ)
    (h : ∀ x y, ∃ z : ℤ, ∀ j ≤ m, tally a b σ j x y ∈ Icc z (z+k)) :
    BobProtocol (tally a b σ m) (refined (size m 1) (k+1)) := by
  let s : ℕ → X → Y → ℝ := fun j x y => ↑(tally a b σ j x y)
  have h₀ : ∀ x y, s 0 x y = 0 := by intro x y; simp [s, tally]
  have hs : VectorSteps s m 1 := by
    intro i _
    have he : (fun x y => s (i+1) x y - s i x y) =
        fun x y => if a i x && b i y then (σ i : ℝ) else 0 := by
      funext x y
      unfold s tally
      rw [sum_range_succ, Int.cast_add, add_sub_cancel_left]
      split <;> simp
    rw [he]
    exact .alice (a i) (fun r _ y => if r && b i y then (σ i:ℝ) else 0) 0
      (fun r => .leaf (fun y => if r && b i y then (σ i:ℝ) else 0) 0)
  have hh : VectorHeights s m (k+1) := by
    intro x y
    obtain ⟨z,hz⟩ := h x y
    have hi : ((Icc 0 m).image fun j => s j x y) ⊆
        (Icc z (z+k)).image (fun r : ℤ => (r:ℝ)) := by
      intro r hr
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨tally a b σ j x y,hz j (mem_Icc.mp hj).2,rfl⟩
    refine (card_le_card hi).trans (card_image_le.trans ?_)
    rw [Int.card_Icc]
    omega
  have hp := (improved_sums hs h₀ hh).map (fun t _ => ⌊t⌋)
  simpa only [s,Int.floor_intCast,refined,size] using hp

end LogRank.Ordered
