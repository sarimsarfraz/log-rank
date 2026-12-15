module
public import LogRank.PowersEntropy.Resolution

/-! Permuting the basis indices and regrouping copies. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [Fintype X]

lemma trace_submatrix (f : ι ≃ κ) (A : Mat κ) : (A.submatrix f f).trace = A.trace :=
  Equiv.sum_comp f (fun j => A j j)

lemma quad_submatrix (f : ι ≃ κ) (A : Mat κ) (v : ι → ℝ) :
    quad (A.submatrix f f) v = quad A (v ∘ f.symm) := by
  rw [quad_trace,quad_trace,← trace_submatrix f (A * _),submatrix_mul _ _ _ f _ f.bijective]
  have he : (projector (v ∘ f.symm)).submatrix f f = projector v := by
    ext i j
    simp [projector,vecMulVec_apply]
  rw [he]

namespace State
variable (ρ σ : State κ) (f : ι ≃ κ)

@[ext]
lemma ext {ρ σ : State κ} (h : ρ.A = σ.A) : ρ = σ := by
  cases ρ
  cases σ
  congr 1

def pull : State ι where
  A := ρ.A.submatrix f f
  psd := ρ.psd.submatrix f
  tr := (trace_submatrix f ρ.A).trans ρ.tr

lemma pull_ac (h : ρ.AC σ) : (ρ.pull f).AC (σ.pull f) := by
  intro v hv
  simp only [pull,quad_submatrix] at hv ⊢
  exact h _ hv

variable [DecidableEq ι] [DecidableEq κ]

def pullResolution : Resolution (ρ.pull f) where
  W := ρ.U.submatrix f f
  w := ρ.eigen ∘ f
  left := by
    rw [transpose_submatrix,← submatrix_mul _ _ _ f _ f.bijective,ρ.U_left,
      submatrix_one _ f.injective]
  right := by
    rw [transpose_submatrix,← submatrix_mul _ _ _ f _ f.bijective,ρ.U_right,
      submatrix_one _ f.injective]
  decomp := by
    rw [transpose_submatrix,← submatrix_diagonal _ f f.injective,
      ← submatrix_mul _ _ _ f _ f.bijective,← submatrix_mul _ _ _ f _ f.bijective,ρ.spectral]
    rfl

lemma pull_H : (ρ.pull f).H = ρ.H := by
  rw [(ρ.pullResolution f).H_eq,H]
  exact congrArg Neg.neg (Equiv.sum_comp f (fun j => ρ.eigen j * log (ρ.eigen j)))

lemma pull_logM : (ρ.pull f).logM = ρ.logM.submatrix f f := by
  rw [(ρ.pullResolution f).logM,logM,submatrix_mul _ _ _ f _ f.bijective,
    submatrix_mul _ _ _ f _ f.bijective,submatrix_diagonal _ f f.injective]
  change ρ.U.submatrix f f * _ * (ρ.U.submatrix f f)ᵀ = _
  rw [transpose_submatrix]
  rfl

lemma pull_rel : (ρ.pull f).rel (σ.pull f) = ρ.rel σ := by
  rw [rel_eq,rel_eq,pull_H,pull_logM]
  change _ - (ρ.A.submatrix f f * _).trace = _
  rw [← submatrix_mul _ _ _ f _ f.bijective,trace_submatrix]

end State

lemma Ensemble.state_apply (e : Ensemble X ι) (i j : ι) :
    e.state.A i j = e.μ.E (fun x => e.s x i * e.s x j) := by
  simp only [state,projector,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,Law.E]

lemma Ensemble.state_pull (e : Ensemble X ι) (d : Ensemble X κ) (f : ι ≃ κ)
    (hμ : e.μ = d.μ) (hs : ∀ x i, e.s x i = d.s x (f i)) :
    e.state = d.state.pull f := by
  have he : e.state.A = (d.state.pull f).A := by
    ext i j
    simp only [state_apply,State.pull,submatrix_apply,hμ,hs]
  exact State.ext he

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq ι]

lemma Ensemble.H_copies (e : Ensemble X ι) (I : Type) [Fintype I] [DecidableEq I] :
    (e.copies I).state.H = e.H (Fintype.card I) := by
  let f := Fintype.equivFin I
  let g : (I → ι) ≃ (Fin (Fintype.card I) → ι) := Equiv.arrowCongr f (Equiv.refl ι)
  have he : (e.copies I).state = (e.ρ (Fintype.card I)).pull g := by
    apply Ensemble.state_pull (e.copies I) (e.copies (Fin (Fintype.card I))) g rfl
    intro x i
    change (∏ a : I, e.s x (i a)) = ∏ a, e.s x (i (f.symm a))
    exact (Equiv.prod_comp f.symm (fun a => e.s x (i a))).symm
  rw [he,State.pull_H,H]

end LogRank.PowersEntropy
