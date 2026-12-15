module
public import LogRank.PPTLinear.Spectral

/-!
# Factorization of limiting rotations on a product state
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Weighted

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : ℕ → State I} {z : ℕ → ℂ} {w : ℂ}

lemma cp_subsequence {V : Mat I} {e : I → ℝ}
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (hp : ∀ i, 0 < e i)
    (ha : Converges (fun n => (A n).A) (diagonalize V (fun i => e i)))
    (hz : Tendsto z atTop (𝓝 w)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Converges (fun n => (A (f n)).cp (z (f n)))
        (diagonalize V (fun i => Complex.exp (w*(log (e i):ℂ)))) := by
  obtain ⟨f,U,d,hf,hu,hu',h,hd⟩ := spectral_subsequence A
  have hD : Converges (fun n => (A (f n)).A) (diagonalize U (fun i => d i)) := by
    have h₀ := diag_basis_limit (d:=fun n i => ((A (f n)).eig i:ℂ)) (e:=fun i => (d i:ℂ))
      h (fun i => Complex.continuous_ofReal.continuousAt.tendsto.comp (hd i))
    simpa only [← show ∀ n, (A (f n)).A = diagonalize (A (f n)).basisM
      (fun i => (A (f n)).eig i) from fun n => (A (f n)).spectral.symm] using h₀
  obtain ⟨hpos,he⟩ := common_basis hu hu' hv hv' (hD.unique (ha.comp hf.tendsto_atTop)) hp
  refine ⟨f,hf,?_⟩
  rw [← he (fun t => Complex.exp (w*(log t:ℂ)))]
  refine diag_basis_limit (d:=fun n i => Complex.exp (z (f n)*(log ((A (f n)).eig i):ℂ))) h
    (fun i => ?_)
  have hl := (Real.continuousAt_log (hpos i).ne').tendsto.comp (hd i)
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((hz.comp hf.tendsto_atTop).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hl))

lemma tensor_spectral (G : State I) (H : State J) :
    G.A ⊗ₖ H.A = diagonalize (G.basisM ⊗ₖ H.basisM)
      (fun i => ((G.eig i.1 * H.eig i.2 : ℝ):ℂ)) := by
  rw [diagonalize,← G.tensor_basis,← Matrix.mul_assoc,← Matrix.mul_assoc,
    basis_unitary G.right H.right,Matrix.one_mul,Matrix.mul_assoc,basis_unitary G.right H.right,
    Matrix.mul_one]
  rfl

lemma tensor_cp {G : State I} {H : State J} (hg : G.A.PosDef) (hh : H.A.PosDef) (w : ℂ) :
    G.cp w ⊗ₖ H.cp w = diagonalize (G.basisM ⊗ₖ H.basisM)
      (fun i => Complex.exp (w*(log (G.eig i.1 * H.eig i.2):ℂ))) := by
  rw [diagonalize,conjTranspose_kronecker,State.cp,State.cp,State.op,State.op,
    mul_kronecker_mul,mul_kronecker_mul]
  congr 2
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [kroneckerMap_apply,diagonal_apply,Prod.mk.injEq,Real.log_mul (G.eig_pos hg i).ne'
    (H.eig_pos hh j).ne',Complex.ofReal_add,mul_add,Complex.exp_add]
  split_ifs <;> simp_all

lemma product_subsequence {G : State I} {H : State J} {P : ℕ → State (I × J)}
    (hg : G.A.PosDef) (hh : H.A.PosDef)
    (hp : Converges (fun n => (P n).A) (G.A ⊗ₖ H.A)) (hz : Tendsto z atTop (𝓝 w)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Converges (fun n => (P (f n)).cp (z (f n))) (G.cp w ⊗ₖ H.cp w) := by
  rw [tensor_spectral] at hp
  rw [tensor_cp hg hh]
  exact cp_subsequence (basis_unitary G.right H.right) (basis_unitary' G.left H.left)
    (fun i => mul_pos (G.eig_pos hg i.1) (H.eig_pos hh i.2)) hp hz

end LogRank.PPT.Linear
