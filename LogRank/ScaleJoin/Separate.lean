module

public import LogRank.ScaleJoin.Identity
public import LogRank.ScaleJoin.Normalize

/-!
# Moving the common scalar into the low product
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {J I : Type} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
  {W : J → Type} {S : I → Type} [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]
  {M : Gauge (∀ i, S i)}

/-- Move the norm of the high product into the low product without
changing the joint vector. If there are no low slots, the original real
witness ensures that the unique empty low product is admissible. -/
lemma separate {w : ∀ j, W j → ℂ} {t : ∀ i, S i → ℂ} {t₀ : ∀ i, S i → ℝ}
    (h₀ : M.adm (product t₀))
    (h : (highId (∀ j, W j) M).admC (productPair (product w) (product t))) :
    ∃ (w' : ∀ j, W j → ℂ) (t' : ∀ i, S i → ℂ),
      (∀ j, cnorm (w' j) ≤ 1) ∧ (∀ i, cnorm (t' i) ≤ 1) ∧ M.admC (product t') ∧
      productPair (product w') (product t') = productPair (product w) (product t) := by
  cases isEmpty_or_nonempty I with
  | inl hI =>
    have hlow : product t = lift (product t₀) := by
      funext a
      simp [product,lift]
    have hw : cnorm (product w) ≤ 1 := by
      have hw' : cnorm (pair (product w) (product t)) ≤ 1 := h.1
      rwa [cnorm_pair,show cnorm (product t) = 1 by simp [product,cnorm],mul_one] at hw'
    obtain ⟨w',hw',he⟩ := bounded_factors hw
    refine ⟨w',t,hw',fun i => isEmptyElim i,hlow.symm ▸ admC_lift h₀,?_⟩
    rw [he]
  | inr hI =>
    obtain ⟨w',hw',he⟩ := extract_scale w
    have hl := admC_id h
    obtain ⟨u,hu⟩ := product_smul (cnorm (product w) : ℂ) t
    rw [← hu] at hl
    obtain ⟨t',ht',ht⟩ := bounded_factors hl.1
    refine ⟨w',t',hw',ht',ht.symm ▸ hl,?_⟩
    rw [ht,hu]
    funext z
    have hm := congrFun he z.1
    simp only [productPair,Pi.smul_apply,smul_eq_mul] at hm ⊢
    rw [← mul_assoc,mul_comm _ (cnorm (product w) : ℂ),hm]

end LogRank.ScaleJoin
