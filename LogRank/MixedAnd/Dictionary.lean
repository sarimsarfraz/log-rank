module
public import LogRank.MixedAnd.Private
public import LogRank.Ordered.Partition

/-!
# Row predicates with bounded range on intersections

Use one coordinate per row. A predicate becomes the conjunction
over the coordinates of the rows on which it vanishes. At a cube
point, the corresponding value is the conjunction of that predicate
over all zero coordinates.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset Switching
open scoped Classical

variable {X Y A : Type} {f : X → Y → Bool} {r n q : ℕ}

def meetValue (K : Finset A) (a : A → X → Bool) (b : Y → ℝ) (c : Y → A → ℝ)
    (L : Finset X) (y : Y) :=
  b y + ∑ i ∈ K with ∀ x ∈ L, a i x = true, c y i

/-- A common family of at most r row predicates. Each column is
affine in those predicates, with at most q values on nonempty meets. -/
def Dictionary (f : X → Y → Bool) (r q : ℕ) : Prop :=
  ∃ (A : Type) (K : Finset A) (a : A → X → Bool) (b : Y → ℝ) (c : Y → A → ℝ),
    K.card ≤ r ∧ (∀ x y, bit (f x y) = meetValue K a b c {x} y) ∧
    ∀ y, ∃ R : Finset ℝ, R.card ≤ q ∧
      ∀ L : Finset X, L.Nonempty → meetValue K a b c L y ∈ R

lemma meet_singleton (K : Finset A) (a : A → X → Bool) (b : Y → ℝ) (c : Y → A → ℝ)
    (x : X) (y : Y) :
    meetValue K a b c {x} y = b y + ∑ i ∈ K with a i x = true, c y i := by
  simp [meetValue]

theorem Dictionary.protocol [Fintype X] (h : Dictionary f r q) (hq : 1 ≤ q) :
    Protocol f (2000 * q^4 * (Nat.clog 2 (2 + r))^6) := by
  obtain ⟨A,K,a,b,c,hk,hf,hr⟩ := h
  let P (x : X) := univ \ ({x} : Finset X)
  let T (i : A) := univ.filter fun x => a i x = false
  let S := K.image T
  let H (y : Y) (s : Finset X) := ∑ i ∈ K with T i = s, c y i
  have he (Z : Finset X) (y : Y) :
      MixedSampling.value S (H y) (b y) Z = meetValue K a b c (univ \ Z) y := by
    unfold MixedSampling.value meetValue H
    rw [sum_fiberwise_eq_sum_filter K _ T (c y)]
    congr 2
    ext i
    by_cases hi : i ∈ K
    · simp only [mem_filter,hi,true_and,show T i ∈ S from mem_image_of_mem _ hi]
      constructor
      · intro h x hx
        obtain ⟨_,hz⟩ := mem_sdiff.mp hx
        by_contra ha
        exact hz (h (mem_filter.mpr ⟨mem_univ _,by simpa using ha⟩))
      intro h x hx
      by_contra hz
      exact Bool.false_ne_true ((mem_filter.mp hx).2.symm.trans
        (h x (mem_sdiff.mpr ⟨mem_univ _,hz⟩)))
    simp [hi]
  have hv (x) (y) : ∃ R : Finset ℝ, R.card ≤ q ∧
      ∀ Z ⊆ P x, MixedSampling.value S (H y) (b y) Z ∈ R := by
    obtain ⟨R,hR,hh⟩ := hr y
    refine ⟨R,hR,fun Z hz => ?_⟩
    rw [he]
    exact hh _ ⟨x,mem_sdiff.mpr ⟨mem_univ _,
      fun h => (mem_sdiff.mp (hz h)).2 (mem_singleton_self _)⟩⟩
  let dec (_ : Y) (z : ℝ) := decide (z = 1)
  have hp := private_range S P H b dec q hq hv
  have heq : (fun x y => dec y (MixedSampling.value S (H y) (b y) (P x))) = f := by
    funext x y
    dsimp only [dec,P]
    rw [he,sdiff_sdiff_self_left,univ_inter,← hf]
    cases f x y <;> norm_num [bit]
  rw [heq] at hp
  exact hp.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.clog_mono_right 2 (Nat.add_le_add_left (card_image_le.trans hk) _)) _))

/-- The row projections of the one-leaves give the converse.
Every nonempty meet retains a subset of the labels of any one row. -/
theorem dictionary_of_protocol (h : Protocol f n) : Dictionary f (2^n) 2 := by
  obtain ⟨m,hm,a,b,he⟩ := Ordered.partition h
  let c (y : Y) (i : ℕ) := bit (b i y)
  let D (L : Finset X) (y : Y) :=
    (range m).filter fun i => (∀ x ∈ L, a i x = true) ∧ b i y = true
  have hd (L : Finset X) (y) :
      meetValue (range m) a (fun _ => 0) c L y = ((D L y).card : ℝ) := by
    unfold meetValue
    rw [zero_add,sum_filter]
    simp only [D,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    refine sum_congr rfl fun i _ => ?_
    unfold c bit
    split_ifs <;> tauto
  have hs (x : X) (y : Y) : (D {x} y).card = if f x y then 1 else 0 := by
    rw [← he]
    simp [D,card_filter,-sum_boole]
  refine ⟨ℕ,range m,a,fun _ => 0,c,by simpa,?_,?_⟩
  · intro x y
    rw [hd,hs]
    cases f x y <;> simp [bit]
  intro y
  refine ⟨{0,1},by simp,fun L hL => ?_⟩
  obtain ⟨x,hx⟩ := hL
  have hl : D L y ⊆ D {x} y := by
    intro i hi
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by simpa using ha x hx,hb⟩
  have ht := (card_le_card hl).trans_eq (hs x y)
  have : (D L y).card = 0 ∨ (D L y).card = 1 := by split at ht <;> omega
  rw [hd]
  rcases this with e|e <;> simp [e]

end LogRank.MixedAnd
