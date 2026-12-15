module

public import LogRank.TransversalEnergy.Spec
public import LogRank.Transversal.Difference

/-!
# Integral normalization of two-valued coefficients
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Energy

variable {S C : Finset X} {c : Finset X → ℝ} {b : Finset X → ℤ} {d : ℕ}

def faces (S : Finset X) (C : Finset X) :=
  (pairs S).filter fun p => p.1 ∪ p.2 = C

/-- The coefficient equation for the square of the normalized polynomial. -/
theorem bool_square (h : ∀ Z ⊆ S, value (fun U => (b U : ℝ)) Z ^ 2 =
    value (fun U => (b U : ℝ)) Z) (hc : C ⊆ S) :
    ∑ p ∈ faces S C, b p.1 * b p.2 = b C := by
  let f (U) : ℝ := b U
  have h₁ : faces S C = faces C C := by
    ext p
    simp only [faces,pairs,mem_filter,mem_product,mem_powerset]
    refine ⟨fun hp => ?_,fun hp => ⟨⟨hp.1.1.trans hc,hp.1.2.trans hc⟩,hp.2⟩⟩
    exact ⟨⟨hp.2 ▸ subset_union_left,hp.2 ▸ subset_union_right⟩,hp.2⟩
  rw [h₁]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum]
  simp only [Int.cast_mul]
  change ∑ p ∈ faces C C, f p.1 * f p.2 = f C
  rw [faces,sum_filter,← diff_value C f]
  change ∑ p ∈ pairs C, contribution C f p = _
  rw [← diff_square]
  exact sum_congr rfl fun Z hZ => congrArg (_ * ·) (h Z ((mem_powerset.mp hZ).trans hc))

structure Normalized (S : Finset X) (c : Finset X → ℝ) (d : ℕ) (b : Finset X → ℤ) : Prop where
  level : ∀ U ⊆ S, b U ≠ 0 → U.card ≤ d
  nz : ∀ U ⊆ S, U.Nonempty → c U ≠ 0 → b U ≠ 0
  square : ∀ C ⊆ S, ∑ p ∈ faces S C, b p.1 * b p.2 = b C

/-- Dividing each nonconstant coefficient by the difference of the
two possible output values gives an integer, by alternating differences. -/
theorem normalize {lo hi : ℝ} (hv : ∀ Z ⊆ S, value c Z = lo ∨ value c Z = hi)
    (hd : ∀ U ⊆ S, c U ≠ 0 → U.card ≤ d) :
    ∃ b, Normalized S c d b := by
  have he : ∃ r : ℝ, r ≠ lo ∧ ∀ Z ⊆ S, value c Z = lo ∨ value c Z = r := by
    by_cases h : hi = lo
    · subst hi
      exact ⟨lo+1,by linarith,fun Z hZ => Or.inl ((hv Z hZ).elim id id)⟩
    exact ⟨hi,h,hv⟩
  obtain ⟨r,hr,hv⟩ := he
  have hh : r - lo ≠ 0 := sub_ne_zero.mpr hr
  let bit (Z : Finset X) : ℤ := if value c Z = lo then 0 else 1
  have hb (Z : Finset X) (hZ : Z ⊆ S) : (r-lo) * (bit Z : ℝ) = value c Z - lo := by
    rcases hv Z hZ with h|h
    · simp [bit,h]
    simp [bit,h,hr]
  let b (U : Finset X) : ℤ := ∑ Z ∈ U.powerset, (-1:ℤ) ^ (U \ Z).card * bit Z
  have scale (U : Finset X) (hU : U ⊆ S) :
      (r-lo) * (b U : ℝ) = c U - if (∅ : Finset X) = U then lo else 0 := by
    have h0 : diff U (fun _ => lo) = if (∅ : Finset X) = U then lo else 0 := by
      simpa using diff_monomial (empty_subset U) lo
    rw [← h0,← diff_value U c]
    unfold b diff
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro Z hZ
    rw [mul_left_comm, hb Z ((mem_powerset.mp hZ).trans hU), mul_sub]
  have hnz (U : Finset X) (hU : U ⊆ S) (hN : U.Nonempty) : b U ≠ 0 ↔ c U ≠ 0 := by
    have he := scale U hU
    rw [ite_eq_right (Ne.symm hN.ne_empty), sub_zero] at he
    rw [← he]
    simp [hh]
  refine ⟨b,?_,fun U hU hN => (hnz U hU hN).mpr,?_⟩
  · intro U hU hn
    rcases U.eq_empty_or_nonempty with rfl|hN
    · exact Nat.zero_le _
    exact hd U hU ((hnz U hU hN).mp hn)
  refine fun C hc => bool_square ?_ hc
  intro Z hZ
  have hf : value (fun U => (b U : ℝ)) Z = bit Z := by
    apply mul_left_cancel₀ hh
    rw [hb Z hZ,value,mul_sum]
    calc
      _ = ∑ U ∈ Z.powerset, (c U - if (∅ : Finset X) = U then lo else 0) :=
        sum_congr rfl fun U hU => scale U ((mem_powerset.mp hU).trans hZ)
      _ = value c Z - lo := by simp [sum_sub_distrib,value]
  rw [hf]
  simp only [bit]
  split <;> norm_num

#print axioms normalize

end Energy

end LogRank.Transversal
