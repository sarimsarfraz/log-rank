module

public import LogRank.PowersRegular.Covariance
public import LogRank.PowersRegular.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Compact minimization on the support of the reference law
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

/-- The original finite variational problem, including the boundary
of the simplex. The posterior will be strictly positive on its face. -/
structure Optimal (p₀ p : Law X) (a : X → ι → ℝ) (η β : ℝ) : Prop where
  ac : p.AC p₀
  value : ∀ q : Law X, q.AC p₀ →
    p.KL p₀ + β * log (ridge a p η).det ≤ q.KL p₀ + β * log (ridge a q η).det

theorem exists_optimal (p₀ : Law X) (a : X → ι → ℝ) (hη : 0 < η) (β : ℝ) :
    ∃ p, Optimal p₀ p a η β := by
  let S := (Set.Icc (0 : X → ℝ) 1 ∩ {u | ∑ x, u x = 1}) ∩ ⋂ x, ⋂ _ : p₀ x = 0, {p : X → ℝ | p x = 0}
  have hs : IsCompact S := (isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)).inter_right
    (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const)
  have mem {q : Law X} (hq : q.AC p₀) : q.mass ∈ S := by
    refine ⟨⟨⟨q.nn,q.le_one⟩,q.total⟩,Set.mem_iInter₂.mpr fun x hx => ?_⟩
    exact le_antisymm (le_of_not_gt fun hp => (hq x hp).ne' hx) (q.nn x)
  let f (u : X → ℝ) :=
    (∑ x, u x * (log (u x) - log (p₀ x))) + β * log (ridge a u η).det
  have hf : ContinuousOn f S := by
    have h₁ : Continuous fun u : X → ℝ => ∑ x, u x * (log (u x) - log (p₀ x)) := by
      refine continuous_finsetSum _ fun x _ => ?_
      simp only [mul_sub]
      exact (Real.continuous_mul_log.comp (continuous_apply x)).sub
        ((continuous_apply x).mul continuous_const)
    have h₂ : Continuous fun u => ridge a u η := by
      exact continuous_const.add (continuous_finsetSum _ fun x _ =>
        (continuous_apply x).smul continuous_const)
    have h₃ : ContinuousOn (fun u => log (ridge a u η).det) S :=
      h₂.matrix_det.continuousOn.log fun u hu =>
        (ridge_pd a ⟨u,hu.1.1.1,hu.1.2⟩ hη).det_pos.ne'
    exact h₁.continuousOn.add (continuousOn_const.mul h₃)
  obtain ⟨u,hu,hm⟩ := hs.exists_isMinOn ⟨_,mem (AC.refl p₀)⟩ hf
  refine ⟨⟨u,hu.1.1.1,hu.1.2⟩,?_,fun _ hq => hm (mem hq)⟩
  intro x hx
  exact lt_of_le_of_ne (p₀.nn x) (fun he => hx.ne' (Set.mem_iInter₂.mp hu.2 x he.symm))

end LogRank.PowersRegular
