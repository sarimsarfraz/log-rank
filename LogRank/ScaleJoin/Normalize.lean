module

public import LogRank.ScaleJoin.Pull

/-!
# Normalization of the individual factors of a rank-one output
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {J : Type} [Fintype J] [DecidableEq J] {W : J → Type} [∀ j, Fintype (W j)]

lemma product_cnorm (w : ∀ j, W j → ℂ) : cnorm (product w) = ∏ j, cnorm (w j) := by
  apply (sq_eq_sq₀ (cnorm_nn _) (prod_nonneg fun _ _ => cnorm_nn _)).mp
  simp only [cnorm_sq,product,norm_prod,← Finset.prod_pow]
  exact (Fintype.prod_sum (fun j a => ‖w j a‖^2)).symm

lemma product_vnorm {w : ∀ j, W j → ℝ} (h : ∀ j, vnorm (w j) ≤ 1) :
    vnorm (product w) ≤ 1 := by
  rw [← cnorm_lift,lift_product,product_cnorm]
  simp only [cnorm_lift]
  exact (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => vnorm_nn _)
    (fun j _ => h j)).trans_eq prod_const_one

lemma extract_scale (w : ∀ j, W j → ℂ) :
    ∃ u : ∀ j, W j → ℂ, (∀ j, cnorm (u j) ≤ 1) ∧
      (cnorm (product w) : ℂ) • product u = product w := by
  let u := fun j => (cnorm (w j) : ℂ)⁻¹ • w j
  refine ⟨u,fun j => ?_,?_⟩
  · simpa [unitDual,cnorm_star,u] using dual_le (star (w j))
  have h (j : J) : (cnorm (w j) : ℂ) • u j = w j := by
    by_cases h0 : cnorm (w j) = 0
    · rw [h0,Complex.ofReal_zero,zero_smul,cnorm_eq_zero.mp h0]
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0),one_smul]
  rw [product_cnorm,Complex.ofReal_prod]
  funext a
  simp only [Pi.smul_apply,smul_eq_mul,product,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => congrFun (h j) (a j)

/-- A bounded product admits a representation by bounded factors. When
there are no factors, the representation remains the empty product. -/
lemma bounded_factors {w : ∀ j, W j → ℂ} (hw : cnorm (product w) ≤ 1) :
    ∃ u : ∀ j, W j → ℂ, (∀ j, cnorm (u j) ≤ 1) ∧ product u = product w := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨w,fun j => isEmptyElim j,rfl⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨u,hu,he⟩ := extract_scale w
    let c (j : J) : ℝ := if i = j then cnorm (product w) else 1
    refine ⟨fun j => (c j : ℂ) • u j,?_,?_⟩
    · intro j
      have hc : |c j| ≤ 1 := by
        dsimp [c]
        split
        · rwa [abs_of_nonneg (cnorm_nn _)]
        simp
      rw [cnorm_real_smul]
      exact (mul_le_of_le_one_left (cnorm_nn _) hc).trans (hu j)
    have hsum : ∏ j, (c j : ℂ) = (cnorm (product w) : ℂ) := by
      rw [← Complex.ofReal_prod,Fintype.prod_ite_eq i (fun _ => cnorm (product w))]
    refine Eq.trans ?_ he
    funext a
    simp only [product,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,hsum]

end LogRank.ScaleJoin
