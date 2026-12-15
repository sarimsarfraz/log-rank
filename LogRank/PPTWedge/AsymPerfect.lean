module
public import LogRank.PPTWedge.AsymExpand

/-! The chosen pair exchanges with the first two letters of the triple. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Asym

variable {A B H S : Type}

variable [DecidableEq S] {i : S}

def swapTwo (i : S) : Perm (Letters S) :=
  Equiv.swap (Sum.inl 0) (Sum.inr (i,0)) * Equiv.swap (Sum.inl 1) (Sum.inr (i,1))

lemma even_swap [Fintype S] (i : S) : phase (swapTwo i) = 1 := by
  rw [swapTwo, phase_mul, phase_swap Sum.inl_ne_inr, phase_swap Sum.inl_ne_inr]
  simp

lemma cross_left (i : S) (p : Fin 3) : swapTwo i (.inl p) =
    ![Sum.inr (i,0), Sum.inr (i,1), Sum.inl 2] p := by
  fin_cases p <;> simp [swapTwo, Equiv.swap_apply_def]

lemma cross_right (i : S) (p : Fin 2) : swapTwo i (.inr (i,p)) = ![Sum.inl 0, Sum.inl 1] p := by
  fin_cases p <;> simp [swapTwo, Equiv.swap_apply_def]

lemma cross_other {j : S} (h : j ≠ i) (p : Fin 2) :
    swapTwo i (.inr (j,p)) = .inr (j,p) := by
  simp [swapTwo, Equiv.swap_apply_def, h]

lemma crossing (r : Others i) (x : TripleWith (Letters S) Unit) (y : Double (Letters S) × Unit) :
    join r (three _ (y.1,x.2)) (two _ (x.1,y.2)) =
      join r (three _ x) (two _ y) ∘ swapTwo i := by
  funext u
  rcases u with (p|⟨j,p⟩)
  · rw [Function.comp_apply, cross_left]
    fin_cases p
    · exact (join_selected r (three _ x) (two _ y) 0).symm
    · exact (join_selected r (three _ x) (two _ y) 1).symm
    · rfl
  by_cases h : j = i
  · subst j
    rw [Function.comp_apply, cross_right, join_selected]
    fin_cases p <;> rfl
  · rw [Function.comp_apply, cross_other h]
    simp [join, h]

variable [Fintype S]

lemma slice_fixed (r : Others i) : test (Letters S) *ᵥ slice r = slice r := by
  refine effect_fixed _ _ (isometry _) (isometry _) _ ?_
  rintro ⟨x,y⟩
  rw [cross, expand, expand, volume_comp _ (crossing r x y), even_swap, one_mul]

lemma perfect_site [Fintype A] [Fintype B] {w : A × (S → B) → ℂ} {M : Mat (A × B)}
    (hw : ∑ x, ‖w x‖ ^ 2 = 1) (i : S)
    (he : ∀ r : Site.Except i → B, M *ᵥ (fun p => w (Site.atSite A B i (p,r))) =
      (fun p => w (Site.atSite A B i (p,r)))) :
    (M * (Site.one (ket w hw) i).A).trace.re = 1 := by
  let G := Site.one (ket w hw) i
  have hmg : M * G.A = G.A := by
    ext x y
    simp only [G, Site.one, Matrix.mul_apply, State.retain_apply, ket, vecMulVec_apply,
      Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact congrArg (fun z => z * star w (Site.atSite A B i (y,r))) (congrFun (he r) x)
  rw [hmg, G.tr, Complex.one_re]

lemma perfect (S : Type) [Fintype S] [DecidableEq S] :
    ∃ w : Inputs S → ℂ, (∀ (σ : Perm S) (z : Inputs S), w (Site.reorder σ z) = w z) ∧
      ∃ hw : ∑ x, ‖w x‖ ^ 2 = 1, Site.Symmetric (ket w hw) ∧
        ∀ i : S, (test (Letters S) * (Site.one (ket w hw) i).A).trace.re = 1 := by
  obtain ⟨z,hz⟩ := exists_ne S
  obtain ⟨c,hc⟩ := scale_unit vec hz
  refine ⟨fun t => c * vec t, fun σ t => congrArg (c * ·) (symmetric σ t), hc, symmetric_state c hc,
    fun i => perfect_site hc i fun r => ?_⟩
  change test (Letters S) *ᵥ (c • slice r) = c • slice r
  rw [mulVec_smul, slice_fixed]

end Asym
end LogRank.PPT.Wedge
