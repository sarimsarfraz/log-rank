module
public import LogRank.PPTSample.Main

/-!
# Averaging a fixed-width difference over the last quarter of a chain
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Sample
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

abbrev Length (k : ℕ) := ↥(Icc ((3*k+3)/4) k)

instance length_nonempty (k : ℕ) : Nonempty (Length k) :=
  ⟨⟨k,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩⟩

namespace Length
variable {k : ℕ}

lemma lower (l : Length k) : (3*k+3)/4 ≤ l.val := (mem_Icc.mp l.property).1

lemma upper (l : Length k) : l.val ≤ k := (mem_Icc.mp l.property).2

lemma scale (l : Length k) : 3*k ≤ 4*l.val := by have := lower l; omega

lemma pos (hk : 0 < k) (l : Length k) : 0 < l.val := by have := scale l; omega

lemma size (k : ℕ) : k ≤ 4 * Fintype.card (Length k) := by
  rw [Fintype.card_coe,Nat.card_Icc]
  omega

end Length

lemma window_sum {k m q : ℕ} (hm : m ≤ (3*k+3)/4) (_hq : q ≤ m)
    (F : ℕ → ℝ) {D : ℝ} (hF : ∀ i, i ≤ k-m+q → |F i| ≤ D) :
    ∑ l : Length k, (F (l.val-m+q) - F (l.val-m)) ≤ q * (2*D) := by
  let a := (3*k+3)/4
  have ha : a ≤ k := by unfold a; omega
  have he (l : ℕ) : F (l-m+q) - F (l-m) =
      ∑ j ∈ range q, (F (l-m+(j+1)) - F (l-m+j)) := by
    simpa only [Nat.add_zero] using (sum_range_sub (fun i => F (l-m+i)) q).symm
  rw [sum_coe_sort (Icc a k) (fun l => F (l-m+q) - F (l-m))]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range q, 2*D := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      let f (i : ℕ) := F (i-m+j)
      have h : ∑ l ∈ Icc a k, (F (l-m+(j+1)) - F (l-m+j)) =
          ∑ l ∈ Ico a (k+1), (f (l+1)-f l) := by
        have hi : Icc a k = Ico a (k+1) := by ext; simp
        rw [← hi]
        refine sum_congr rfl fun l hl => ?_
        have hml := hm.trans (mem_Icc.mp hl).1
        have he : l-m+(j+1) = l+1-m+j := by omega
        exact congrArg (fun z => F z - F (l-m+j)) he
      rw [h,sum_Ico_sub f (by omega)]
      unfold f
      linarith only [(abs_le.mp (hF (k+1-m+j) (by omega))).2,
        (abs_le.mp (hF (a-m+j) (by omega))).1]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem window {k m q : ℕ} (hk : 0 < k) (hm : m ≤ (3*k+3)/4) (hq : q ≤ m)
    (F : ℕ → ℝ) {D : ℝ} (hF : ∀ i, i ≤ k-m+q → |F i| ≤ D) :
    (equiprobable (Length k)).E (fun l => F (l.val-m+q) - F (l.val-m)) ≤ 8*D*q/k := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hF 0 (Nat.zero_le _))
  have hsize : (k:ℝ) ≤ 4 * Fintype.card (Length k) := by exact_mod_cast Length.size k
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [equiprobable_E]
  refine (mul_le_mul_of_nonneg_left (window_sum hm hq F hF) (by positivity)).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hsize (show 0 ≤ D*q by positivity)]

end LogRank.PPT.Sample
