module
public import LogRank.PPTView.Range

/-! Choosing one increment in the final quarter of a finite chain. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

lemma window {k : ℕ} (hk : 0 < k) (F : ℕ → ℝ) {D : ℝ} (hn : 0 ≤ D)
    (hu : F k ≤ D) (hl : -D ≤ F (3*k/4)) :
    ∃ i : ℕ, i < k ∧ 3*k ≤ 4*(i+1) ∧ F (i+1) - F i ≤ 8*D/k := by
  let a := 3*k/4
  have ha : a < k := by dsimp [a]; omega
  by_contra! h
  have hc : ∑ _ ∈ Ico a k, 8*D/k < ∑ j ∈ Ico a k, (F (j+1) - F j) := by
    apply sum_lt_sum_of_nonempty ⟨a,mem_Ico.mpr ⟨le_rfl,ha⟩⟩
    intro i hi
    obtain ⟨hi,hj⟩ := mem_Ico.mp hi
    apply h i hj
    dsimp [a] at hi
    omega
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,sum_Ico_sub F ha.le] at hc
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hw : (k:ℝ) ≤ 4*((k-a:ℕ):ℝ) := by
    exact_mod_cast (show k ≤ 4*(k-a) by dsimp [a]; omega)
  have hb : 2*D ≤ ((k-a:ℕ):ℝ)*(8*D/k) := by
    rw [← mul_div_assoc,le_div_iff₀ hk']
    nlinarith only [mul_le_mul_of_nonneg_left hw hn]
  dsimp [a] at hb hc
  linarith only [hb,hc,hu,hl]

end LogRank.PPT.Mirror
