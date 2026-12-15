module

public import LogRank.PowersRegular.Minimum

/-!
# Supporting functionals and stationarity without differentiation
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

def gibbs (p₀ : Law X) (T : Mat ι) (a : X → ι → ℝ) (β : ℝ) :=
  tilt p₀ fun x => -(β * score T a 1 x)

namespace Optimal

variable (hop : Optimal p₀ p a η β) (hη : 0 < η) (hβ : 0 < β) (hT : White T a p η)
include hop hη hT

/-- The Gibbs posterior gives a supporting affine functional to
the minimum. This argument does not differentiate at zero weights. -/
lemma tangent (hq : q.AC p₀) :
    β * ((T * ridge a q η * Tᵀ).trace - Fintype.card ι - log (T * ridge a q η * Tᵀ).det) ≤
      q.KL (gibbs p₀ T a β) - p.KL (gibbs p₀ T a β) := by
  have hw := (logdet_whiten (ridge_pd a q hη) (ridge_pd a p hη) hT).2
  rw [hT.diff_one,hw,gibbs,KL_tilt _ _ hq,KL_tilt _ _ hop.ac,
    E_neg,E_neg,E_mul_left,E_mul_left]
  linarith only [hop.value q hq]

include hβ

lemma posterior : p = gibbs p₀ T a β := by
  let q := gibbs p₀ T a β
  have hq : q.AC p₀ := tilt_AC _ _
  have hz : q.KL q = 0 := by simp only [KL,sub_self,E_const]
  have hu : (T * ridge a q η * Tᵀ).PosDef :=
    (logdet_whiten (ridge_pd a q hη) (ridge_pd a p hη) hT).1
  have hh : 0 ≤ q.KL q - p.KL q :=
    (mul_nonneg hβ.le (sub_nonneg.mpr (logdet_trace hu))).trans (hop.tangent hη hT hq)
  exact eq_of_KL_nonpos (hop.ac.trans (AC_tilt _ _))
    (by change p.KL q ≤ 0; exact (sub_nonneg.mp hh).trans_eq hz)

lemma shift_cost (hq : q.AC p) :
    β * ((T * ridge a q η * Tᵀ).trace - Fintype.card ι - log (T * ridge a q η * Tᵀ).det) ≤
      q.KL p := by
  have hh := hop.tangent hη hT (hq.trans hop.ac)
  rw [← hop.posterior hη hβ hT,show p.KL p = 0 by simp only [KL,sub_self,E_const],sub_zero] at hh
  exact hh

/-- The full matrix estimate specialized to one scalar quadratic test. -/
lemma compare (hF : Contractive F) {t : ℝ} (ht : |t| ≤ 1/2) (hq : q.AC p) :
    β * (t * (q.E (score T a F) - p.E (score T a F)) - 2 * Fintype.card ι * t^2) ≤
      q.KL p := by
  have hu := (logdet_whiten (ridge_pd a q hη) (ridge_pd a p hη) hT).1
  obtain ⟨hpd,hshift⟩ := logdet_shift hF ht
  have he := logdet_tangent hu hpd
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul] at he
  refine le_trans ?_ (hop.shift_cost hη hβ hT hq)
  refine mul_le_mul_of_nonneg_left ?_ hβ.le
  rw [← hT.diff]
  linarith only [he,hshift]

end Optimal

end LogRank.PowersRegular
