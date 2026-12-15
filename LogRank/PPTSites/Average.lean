module
public import LogRank.PPTSites.Single

/-! Uniform mixtures of states and compatibility with taking marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


def equiprobable (I : Type) [Fintype I] [Nonempty I] : Law I where
  mass _ := 1/(Fintype.card I:ℝ)
  nn _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ (by positivity)]

lemma equiprobable_E (I : Type) [Fintype I] [Nonempty I] (f : I → ℝ) :
    (equiprobable I).E f = (1/(Fintype.card I:ℝ)) * ∑ i, f i := by
  simp only [Law.E,equiprobable,Finset.mul_sum]

lemma average_A [Nonempty I] (G : I → State A) :
    (mean (equiprobable I) G).A = (1/(Fintype.card I:ℝ)) • ∑ i, (G i).A := by
  simp only [mean,equiprobable,Finset.smul_sum]

lemma mean_retain (μ : Law I) (G : I → State A) (e : B × C ≃ A) :
    (mean μ G).retain e = mean μ (fun i => (G i).retain e) := by
  apply State.ext
  ext x y
  rw [State.retain_apply]
  simp only [mean,Matrix.sum_apply,Matrix.smul_apply,State.retain_apply,Finset.smul_sum]
  exact sum_comm

lemma mean_pull (μ : Law I) (G : I → State A) (e : B ≃ A) :
    (mean μ G).pull e = mean μ (fun i => (G i).pull e) := by
  apply State.ext
  ext x y
  rw [State.pull_apply]
  simp only [mean,Matrix.sum_apply,Matrix.smul_apply,State.pull_apply]

lemma mean_const (μ : Law I) (G : State A) : mean μ (fun _ => G) = G := by
  apply State.ext
  simp only [mean,← Finset.sum_smul,μ.total,one_smul]

lemma mean_posDef (μ : Law I) (G : I → State A) (hp : ∀ i, (G i).A.PosDef)
    (hμ : ∀ i, 0 < μ i) : (mean μ G).A.PosDef := by
  obtain ⟨i,_⟩ := μ.exists_pos
  exact posDef_sum ⟨i,mem_univ _⟩ fun j _ => (hp j).smul (hμ j)

end LogRank.PPT
