module
public import LogRank.PPTMessage.Effect

/-! Products of two state matrices and their spectra in a product basis. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def State.tensor (ρ : State I) (σ : State J) : State (I × J) where
  A := ρ.A ⊗ₖ σ.A
  psd := by
    classical
    rw [← product_factor]
    exact posSemidef_self_mul_conjTranspose _
  tr := product_trace ρ σ

lemma State.tensor_apply (ρ : State I) (σ : State J) (i k : I) (j l : J) :
    (ρ.tensor σ).A (i,j) (k,l) = ρ.A i k * σ.A j l := rfl

variable [DecidableEq I] [DecidableEq J]

lemma basis_unitary {U : Mat I} {V : Mat J} (hu : U*Uᴴ = 1) (hv : V*Vᴴ = 1) :
    (U ⊗ₖ V)*(U ⊗ₖ V)ᴴ = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv,one_kronecker_one]

lemma basis_unitary' {U : Mat I} {V : Mat J} (hu : Uᴴ*U = 1) (hv : Vᴴ*V = 1) :
    (U ⊗ₖ V)ᴴ*(U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv,one_kronecker_one]

lemma State.tensor_basis (ρ : State I) (σ : State J) :
    (ρ.basisM ⊗ₖ σ.basisM)ᴴ * (ρ.tensor σ).A * (ρ.basisM ⊗ₖ σ.basisM) =
      diagonal (fun i => ((ρ.eig i.1 * σ.eig i.2 : ℝ):ℂ)) := by
  change (ρ.basisM ⊗ₖ σ.basisM)ᴴ * (ρ.A ⊗ₖ σ.A) * _ = _
  rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    ρ.basis_diag,σ.basis_diag]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [kroneckerMap_apply,Matrix.diagonal_apply,ite_mul,mul_ite,ite_and]
  split_ifs <;> rfl

end LogRank.PPT
