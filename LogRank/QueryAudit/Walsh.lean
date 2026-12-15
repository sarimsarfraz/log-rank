module
public import LogRank.QueryAudit.Mask
public import LogRank.Rank

/-! Subset-indexed Walsh coefficients, normalized by the size of the binary cube. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

variable {n : ℕ}

/-- The ordinary real Walsh transform indexed by subsets of coordinates. -/
def walsh (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x, f x * (if (∑ i ∈ S, x i) = 0 then 1 else -1)) / 2^n

def walshCount (f : Cube n → ℝ) : ℕ := (univ.filter fun S => walsh f S ≠ 0).card

def χ (S : Finset (Fin n)) : AddChar (Cube n) ℂ :=
  AddChar.mk (fun x => if parity S x = 0 then 1 else -1) (by simp) (by
    intro x y
    rw [map_add]
    have h : (1:ZMod 2) + 1 = 0 := by decide
    rcases bit (parity S x) with hx|hx <;> rcases bit (parity S y) with hy|hy <;>
      simp [hx,hy,h])

lemma χ_unit (S : Finset (Fin n)) (i : Fin n) :
    χ S (unit i) = if i ∈ S then -1 else 1 := by
  by_cases hi : i ∈ S <;> simp [χ,parity_unit,hi]

theorem χ_bijective : Function.Bijective (χ (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · intro S T h
    ext i
    have he := congrArg (fun q : AddChar (Cube n) ℂ => q (unit i)) h
    rw [χ_unit,χ_unit] at he
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> norm_num [hs,ht] at *
  · rw [Fintype.card_finset,AddChar.card_eq]
    simp [Cube,ZMod.card]

theorem walsh_eq (f : Cube n → Bool) (S : Finset (Fin n)) :
    (walsh (fun x => sign (f x)) S : ℂ) = coeff f (χ S) := by
  rw [walsh,coeff,Complex.ofReal_div,Complex.ofReal_sum]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_mul]
    change _ = _ * conj (if (∑ i ∈ S, x i) = 0 then 1 else -1 : ℂ)
    split <;> simp
  · simp [Cube,ZMod.card]

theorem walsh_count (f : Cube n → Bool) :
    walshCount (fun x => sign (f x)) = sparsity f := by
  unfold walshCount sparsity
  refine card_bij (fun S _ => χ S) ?_ (fun _ _ _ _ h => χ_bijective.injective h) ?_
  · intro S hS
    simpa only [mem_support,← walsh_eq,Ne,Complex.ofReal_eq_zero] using
      (mem_filter.mp hS).2
  · intro q hq
    obtain ⟨S,rfl⟩ := χ_bijective.surjective q
    refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    simpa only [mem_support,← walsh_eq,Ne,Complex.ofReal_eq_zero] using hq

theorem walsh_rank (f : Cube n → Bool) :
    (additionMatrix f).rank = walshCount (fun x => sign (f x)) := by
  rw [rank_identity,walsh_count]

end LogRank.QueryAudit
