module

public import LogRank.TransversalExtra.Doubled
public import LogRank.TransversalParity.Numeric

/-!
# The obstruction modulo eight through degree sixteen
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Energy Triple Adjacent

/-- The separated local bill, summed over the partial transversals of
one fixed codimension. -/
theorem Pattern.separated_bound [Fintype I] {a : I → Fin 3 → X} {b : Finset X → ℤ}
    (h : Pattern a b 4) (ha : Function.Injective (Function.uncurry a))
    (hb : BitPolynomial (ground a) b (Fintype.card I))
    {m : ℕ} (hm : m < Fintype.card I) (hl : 2 < m) :
    let d := Fintype.card I
    let B := bill (ground a) (scaled (ground a) b d) d
    16 * ((3^(d-m) * d.choose m:ℕ):ℤ) ≤ 4 * B m + 4 * ((d-m+1:ℕ):ℤ) * B (m-1)
      + ((d-m+2).choose 2 : ℤ) * B (m-2) := by
  intro d B
  let S := ground a
  let A := scaled S b d
  let Z U := A U ^ 2
  calc
    _ = ∑ _ ∈ faces a m, (16:ℤ) := by
      rw [sum_const,nsmul_eq_mul,faces_card ha hm.le,mul_comm]
    _ ≤ ∑ V ∈ faces a m, (4 * up S Z 0 V + 4 * up S Z 1 V + up S Z 2 V) :=
      sum_le_sum fun _ hv => h.separated_charge ha hb (face_in_core hv hm hl)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
      apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (billed a A hm
        (by omega : 0 < m)) (by norm_num : (0:ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left
        (billed a A hm (by omega : 1 < m)) (by norm_num : (0:ℤ) ≤ 4))) (billed a A hm hl)).trans
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,
        Nat.choose_one_right,mul_assoc]
      exact le_rfl

lemma separated_arithmetic (B : ℕ → ℤ) (hn : ∀ i, 0 ≤ B i)
    (hp : ∀ m : ℕ, m < 16 → 2 < m →
      16 * ((3^(16-m) * (16:ℕ).choose m:ℕ):ℤ) ≤
        4 * B m + 4 * ((16-m+1:ℕ):ℤ) * B (m-1) + ((16-m+2).choose 2:ℤ) * B (m-2))
    (hb : ∑ i ∈ range 7, B i ≤ 4^(16-1:ℕ) - 3^16 * 4^2) : False := by
  have h₃ := hp 3 (by decide) (by decide)
  have h₄ := hp 4 (by decide) (by decide)
  have h₅ := hp 5 (by decide) (by decide)
  have h₆ := hp 6 (by decide) (by decide)
  simp only [sum_range_succ,sum_range_zero] at hb
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
    at h₃ h₄ h₅ h₆ hb
  have h : _ := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℤ) ≤ 95))
    (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℤ) ≤ 51))) (add_le_add
    (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℤ) ≤ 89))
    (mul_le_mul_of_nonneg_left h₆ (by norm_num : (0:ℤ) ≤ 83)))
  linarith only [h,hb,hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6]

theorem modulo_eight_sixteen : ModularObstruction 4 16 := by
  intro I X _ _ a hd ha b hb h
  by_cases hl : Fintype.card I ≤ 15
  · exact modulo_eight a hl ha b hb h
  have hd' : Fintype.card I = 16 := by omega
  let d := Fintype.card I
  let S := ground a
  let A := scaled S b d
  have he : mass S d A ≤ (4:ℤ)^(d-1)-3^d*4^2 :=
    le_sub_iff_add_le.mpr (split_budget ha hb (h.big ha))
  have hp := (bill_le S A d (range 7)).trans he
  have hq := fun m hm h₁ => h.separated_bound ha hb (m:=m) hm h₁
  apply separated_arithmetic (bill S A d) (bill_nonneg S A d)
  · intro m hm h₁
    have hq' := hq m (by omega) h₁
    simpa only [d,A,S,hd'] using hq'
  simpa only [d,hd'] using hp

#print axioms modulo_eight_sixteen

end LogRank.Transversal
