module
public import LogRank.SimpleDegree.Exceptional.Eight.Even

/-! The 128 half-integral roots, with the eighth sign determined by parity. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


namespace Root

abbrev OddCode := Fin 7 → Bool

def leading (b : OddCode) : ℤ :=
  if (∑ i, digit (b i)) % 4 = 1 then -1 else 1

def oddCoord (b : OddCode) : Coord :=
  Fin.cons (α := fun _ : Fin 8 => ℤ) (leading b) (fun i => digit (b i))

lemma odd_range (b : OddCode) (i : Index) : oddCoord b i = -1 ∨ oddCoord b i = 1 := by
  cases i using Fin.cases with
  | zero =>
    rw [oddCoord,Fin.cons_zero,leading]
    split <;> simp
  | succ i =>
    rw [oddCoord,Fin.cons_succ]
    exact (digit_range _).symm

lemma odd_dvd (b : OddCode) : 4 ∣ ∑ i, oddCoord b i := by
  rw [Fin.sum_univ_succ]
  simp only [oddCoord,Fin.cons_zero,Fin.cons_succ]
  have h : (∑ i, digit (b i)) = 7 - 2 * ∑ i, (if b i then (1:ℤ) else 0) := by
    have he (i : Fin 7) : digit (b i) = 1 - 2 * (if b i then (1:ℤ) else 0) := by
      rw [digit]
      split <;> decide
    simp only [he,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin]
    simp
  rw [leading]
  split <;> omega

def oddRoot (b : OddCode) : Root :=
  ⟨oddCoord b,by
    refine ⟨fun i => ?_, odd_dvd b,?_⟩
    · have hi := odd_range b i
      have hj := odd_range b 0
      omega
    rw [dotProduct]
    have hs (i : Index) (_hi : i ∈ univ) : oddCoord b i * oddCoord b i = 1 := by
      rcases odd_range b i with h|h <;> rw [h] <;> decide
    rw [sum_eq_card_nsmul hs]
    simp [Index]⟩

lemma odd_zero (b : OddCode) : ¬2 ∣ (oddRoot b).coord 0 := by
  change ¬2 ∣ oddCoord b 0
  have := odd_range b 0
  omega

lemma oddRoot_injective : Function.Injective oddRoot := by
  intro a b h
  funext i
  exact digit_injective (congrArg (fun x : Root => x.coord i.succ) h)

lemma odd_cases (x : Root) (h : ¬2 ∣ x.coord 0) : ∃ c, oddRoot c = x := by
  let b (i : Fin 7) := decide (x.coord i.succ = -1)
  have hr (i : Index) : x.coord i = -1 ∨ x.coord i = 1 := by
    have hp := x.parity i
    have hb := x.bound_coord i
    omega
  have hs (i : Fin 7) : (oddRoot b).coord i.succ = x.coord i.succ := by
    change digit (b i) = _
    rcases hr i.succ with he | he <;> simp [b,digit,he]
  refine ⟨b,?_⟩
  ext i
  cases i using Fin.cases with
  | succ i => exact hs i
  | zero =>
    have hx := x.sum_four
    have hb := (oddRoot b).sum_four
    rw [Fin.sum_univ_succ] at hx hb
    simp_rw [hs] at hb
    have ht : (oddRoot b).coord 0 = -1 ∨ (oddRoot b).coord 0 = 1 := odd_range b 0
    have h₀ := hr 0
    omega

end Root
end LogRank.Exceptional.Eight
