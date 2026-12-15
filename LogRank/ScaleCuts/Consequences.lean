module
public import LogRank.ScaleCuts.Multi

/-! A common choice of constants for all four consequences of linear transfer. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

def Pencils (C : ℝ) (L : ℕ) : Prop :=
  Cover C L ∧ Operator C L ∧ Relative C L ∧ Multi C L

theorem pencils (h : LinearTransfer C L) (hc : 0 ≤ C) :
    ∃ (c : ℝ) (l : ℕ), 1 ≤ c ∧ 1 ≤ l ∧
      ∀ {c' : ℝ} {l' : ℕ}, c ≤ c' → l ≤ l' → Pencils c' l' := by
  let D := C+16
  let E := 4*D
  let i := L+16
  let j := 2*i+16
  let k := liftDegree E * j + 16
  let l := 2 * (liftDegree E * k) + k + j + i
  have hd : 1 ≤ D := by unfold D; linarith
  have he : 0 ≤ E := by unfold E; linarith
  have h₁ : Cover D i := cover h hc le_rfl (by unfold i; omega) (by unfold i; omega)
  have h₂ : Operator E j := operator_of_cover h₁ le_rfl (by unfold j; omega) (by unfold j; omega)
  have h₃ : Relative E k := relative_of_operator h₂ he le_rfl (by unfold k; omega)
    (by unfold k; omega)
  have h₄ : 16 ≤ i := by unfold i; omega
  refine ⟨E,l,by unfold E; linarith,by unfold l; omega,?_⟩
  intro c' l' hc' hl'
  have h₅ : 2 * (liftDegree E * k) ≤ l' ∧ k ≤ l' ∧ j ≤ l' ∧ i ≤ l' := by
    unfold l at hl'
    omega
  obtain ⟨ha,hb,hd',hi⟩ := h₅
  exact ⟨cover h hc (by unfold E D at hc'; linarith)
      (le_trans (by unfold i; omega) hi) (h₄.trans hi),
    operator_of_cover h₁ hc' (by unfold j at hd'; omega) (h₄.trans hi),
    relative_of_operator h₂ he hc' (by unfold k at hb; omega) (h₄.trans hi),
    multi_of_relative h₃ he hc' ha⟩

end LogRank.ScaleCuts
