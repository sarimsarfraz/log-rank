module

public import LogRank.ScaleAlgebra.Swap

/-!
# The average pairing and the number of terms with no exchange
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma sum_injection {f : I → J} (hf : Function.Injective f) {g : J → ℝ}
    (hg : ∀ j, 0 ≤ g j) : ∑ i, g (f i) ≤ ∑ j, g j := by
  rw [← sum_image hf.injOn]
  exact sum_le_univ_sum_of_nonneg hg

lemma injection_lower {f : I → J} (hf : Function.Injective f)
    (g : J → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hl : ∀ j, -d ≤ g j) (h : ∀ i, g (f i) = 1) :
    (Fintype.card I : ℝ) ≤ ∑ j, g j + (Fintype.card J:ℝ) * d := by
  have hh := sum_injection hf (g := fun j => g j + d)
    (fun j => neg_le_iff_add_nonneg.mp (hl j))
  simp only [h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd)).trans hh

lemma parallel_count [DecidableEq I] [DecidableEq J] [DecidableEq K] (e : I ⊕ J ≃ K) :
    (Fintype.card (Equiv.Perm K) : ℝ) ≤
      (2:ℝ)^Fintype.card K * Fintype.card (Equiv.Perm I × Equiv.Perm J) := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_perm,
    ← Fintype.card_congr e,Fintype.card_sum]
  norm_cast
  rw [← Nat.add_choose_mul_factorial_mul_factorial,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma average_lower (g : Equiv.Perm (A ⊕ A) → Equiv.Perm (B ⊕ B) → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (hl : ∀ σ τ, -d ≤ g σ τ)
    (h : ∀ p q, g (parallel p) (parallel q) = 1) :
    ((2:ℝ)^(2 * (Fintype.card A + Fintype.card B)))⁻¹ - d ≤
    (Fintype.card (Equiv.Perm (A ⊕ A)) : ℝ)⁻¹ *
    (Fintype.card (Equiv.Perm (B ⊕ B)) : ℝ)⁻¹ * ∑ σ, ∑ τ, g σ τ := by
  let X := Equiv.Perm (A ⊕ A)
  let Y := Equiv.Perm (B ⊕ B)
  let Z := (Equiv.Perm A × Equiv.Perm A) × (Equiv.Perm B × Equiv.Perm B)
  let f : Z → X × Y := Prod.map parallel parallel
  have hf : Function.Injective f := Prod.map_injective.mpr ⟨parallel_injective,parallel_injective⟩
  let c : ℝ := 2^(2 * (Fintype.card A + Fintype.card B))
  have hc : 0 < c := by unfold c; positivity
  have hs := injection_lower hf (fun p => g p.1 p.2) hd (fun p => hl p.1 p.2)
    (fun p => h p.1 p.2)
  have hcard : (Fintype.card (X × Y):ℝ) ≤ c * Fintype.card Z := by
    have ha := parallel_count (Equiv.refl (A ⊕ A))
    have hb := parallel_count (Equiv.refl (B ⊕ B))
    rw [Fintype.card_sum] at ha hb
    unfold X Y c Z
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
      show 2 * (Fintype.card A + Fintype.card B) =
        Fintype.card A + Fintype.card A + (Fintype.card B + Fintype.card B) by omega,
      pow_add,mul_mul_mul_comm]
    exact mul_le_mul ha hb (by positivity) (by positivity)
  have hh := (inv_mul_le_iff₀ hc).mpr hcard
  rw [Fintype.sum_prod_type] at hs
  rw [← mul_inv,← Nat.cast_mul,← Fintype.card_prod,le_inv_mul_iff₀ (by positivity)]
  change (Fintype.card (X × Y):ℝ) * (c⁻¹ - d) ≤ _
  linarith only [hs,hh]

variable {a b : ℕ} {W V : Type} [Fintype W] [Fintype V]

lemma average_test {F G : Matrix (Fin a → W) (Fin b → V) ℝ}
    (hf : BiSymmetric F) (hg : BiSymmetric G) (he : ip F G = 1)
    {δ : ℝ} (hd : δ^2 ≤ ((2:ℝ)^(2*(a+b)+1))⁻¹)
    (h : ∀ S T, -(δ^2) ≤
      ((across S T F * (across S T G)ᵀ) * (across S T F * (across S T G)ᵀ)).trace) :
    ((2:ℝ)^(2*(a+b)+1))⁻¹ ≤ ip (tensorSquare F) (dualSquare G) := by
  have ht := average_lower (term F G) (sq_nonneg δ) (term_lower hf hg h)
    (fun p q => by rw [term_parallel hf,he,one_pow])
  rw [Fintype.card_fin,Fintype.card_fin] at ht
  rw [dualSquare_average]
  refine le_trans ?_ ht
  rw [pow_succ (2:ℝ),mul_inv] at hd ⊢
  linarith

/-- The dual test reduces the nuclear bound to cut estimates and a bound for
the operator norm of the test matrix. -/
theorem nuclear_of_test {F G : Matrix (Fin a → W) (Fin b → V) ℝ}
    (hf : BiSymmetric F) (hg : BiSymmetric G) (he : ip F G = 1)
    {δ : ℝ} (hd : δ^2 ≤ ((2:ℝ)^(2*(a+b)+1))⁻¹)
    (h : ∀ S T, -(δ^2) ≤
      ((across S T F * (across S T G)ᵀ) * (across S T F * (across S T G)ᵀ)).trace)
    {r : ℝ} (hr : Small (r • G)) :
    r^2 * ((2:ℝ)^(2*(a+b)+1))⁻¹ ≤ nuclear (tensorSquare F) := by
  have ht := (le_abs_self _).trans (ScaleNuclear.dual (tensorSquare F) (dualSquare_small hr))
  rw [ip_smul_right] at ht
  exact (mul_le_mul_of_nonneg_left (average_test hf hg he hd h) (sq_nonneg _)).trans ht

#print axioms nuclear_of_test

end LogRank.ScaleAlgebra
