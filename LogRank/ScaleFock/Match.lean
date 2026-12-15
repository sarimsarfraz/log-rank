module

public import LogRank.ScaleFock.Words

/-!
# The factorial number of matchings of two words
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {A W : Type}

abbrev Fiber (x : A → W) (w : W) := {i // x i = w}

abbrev Matches (x y : A → W) := {σ : Equiv.Perm A // ∀ i, x i = y (σ i)}

/-- A matching is exactly a family of bijections of the letter fibers. -/
def matchEquiv (x y : A → W) : Matches x y ≃ (∀ w, Fiber x w ≃ Fiber y w) where
  toFun σ w := σ.val.subtypeEquiv (fun i => by rw [σ.property i])
  invFun f :=
    ⟨(Equiv.sigmaFiberEquiv x).symm.trans
      ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv y)),
      fun i => (f (x i) ⟨i,rfl⟩).property.symm⟩
  left_inv σ := by
    apply Subtype.ext
    exact Equiv.ext (fun i => rfl)
  right_inv f := by
    funext w
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    exact Subtype.ext rfl

variable [Fintype A] [DecidableEq A] [Fintype W]

lemma card_match (x y : A → W) (h : counts x = counts y) :
    Fintype.card (Matches x y) = factorial (counts x) := by
  rw [Fintype.card_congr (matchEquiv x y),Fintype.card_pi,factorial]
  refine prod_congr rfl fun w _ => ?_
  have hh : Fintype.card (Fiber x w) = Fintype.card (Fiber y w) := by
    rw [← counts_apply,h,counts_apply]
  exact (Fintype.card_equiv (Fintype.equivOfCardEq hh)).trans
    (congrArg Nat.factorial (counts_apply x w).symm)

omit [Fintype W] in
lemma card_mismatch (x y : A → W) (h : counts x ≠ counts y) :
    Fintype.card (Matches x y) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun σ => h ?_⟩
  exact (congrArg counts (funext σ.property : x = y ∘ σ.val)).trans (counts_comp y _)

lemma match_sum (x y : A → W) :
    (∑ σ : Equiv.Perm A, ∏ i, if x i = y (σ i) then (1:ℝ) else 0) =
      if counts x = counts y then (factorial (counts x) : ℝ) else 0 := by
  simp only [Finset.prod_boole,mem_univ,forall_true_left,Finset.sum_boole,
    ← Fintype.card_subtype]
  split
  · rename_i h
    exact congrArg Nat.cast (card_match x y h)
  rename_i h
  exact (congrArg Nat.cast (card_mismatch x y h)).trans Nat.cast_zero

end LogRank.ScaleFock
