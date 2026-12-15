module
public import LogRank.PPTMessage.Holevo

/-! The Holevo information of a fixed family is concave in its label law. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


structure Blend (μ ν η : Law X) (t : ℝ) : Prop where
  lower : 0 ≤ t
  upper : t ≤ 1
  mix : ∀ x, μ x = t * ν x + (1-t)*η x

lemma state_ext {ρ σ : State I} (h : ρ.A = σ.A) : ρ = σ := by
  cases ρ
  cases σ
  congr

namespace Blend
variable {μ ν η : Law X} {t : ℝ} (b : Blend μ ν η t)
include b

lemma E (f : X → ℝ) : μ.E f = t * ν.E f + (1-t)*η.E f := by
  simp only [Law.E,b.mix,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

def weights (b : Blend μ ν η t) : Law Bool where
  mass j := if j then t else 1-t
  nn _ := by split <;> first | exact b.lower | exact sub_nonneg.mpr b.upper
  total := by simp

lemma mean_mix (ρ : X → State I) :
    mean μ ρ = mean b.weights (fun j : Bool => if j then mean ν ρ else mean η ρ) := by
  apply state_ext
  simp only [mean,weights,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    b.mix,add_smul,mul_smul,sum_add_distrib,Finset.smul_sum]

lemma holevo_le [DecidableEq I] (ρ : X → State I) :
    t * holevo ν ρ + (1-t)*holevo η ρ ≤ holevo μ ρ := by
  have h := concave b.weights (fun j : Bool => if j then mean ν ρ else mean η ρ)
  rw [← b.mean_mix ρ] at h
  simp only [weights,Law.E,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at h
  unfold holevo
  rw [b.E]
  unfold Law.E
  linarith only [h]

end Blend

end LogRank.PPT.Sim
