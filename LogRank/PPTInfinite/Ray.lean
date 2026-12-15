module
public import LogRank.PPTInfinite.Cone

/-! At an extreme point, each positive summand is on the same ray. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


variable {M P Q : Mat (A × (R → B))} {c : ℝ}

lemma extreme_pair (h : M ∈ (tower A B R).extremePoints ℝ)
    (hp : Cone P) (hq : Cone Q) (he : P+Q = c • M)
    (ht : 0 < P.trace.re) (hu : 0 < Q.trace.re) : P = P.trace.re • M := by
  have hsum : P.trace.re + Q.trace.re = c := by
    rw [← Complex.add_re,← trace_add,he,trace_smul,(tower_density h.1).2,
      Complex.real_smul,mul_one,Complex.ofReal_re]
  have hc : 0 < c := hsum ▸ add_pos ht hu
  have hs : M ∈ openSegment ℝ (P.trace.re⁻¹ • P) (Q.trace.re⁻¹ • Q) := by
    refine ⟨P.trace.re/c,Q.trace.re/c,div_pos ht hc,div_pos hu hc,
      by rw [← add_div,hsum,div_self hc.ne'],?_⟩
    rw [smul_smul,smul_smul,show P.trace.re/c * P.trace.re⁻¹ = c⁻¹ by field_simp,
      show Q.trace.re/c * Q.trace.re⁻¹ = c⁻¹ by field_simp,← smul_add,he,inv_smul_smul₀ hc.ne']
  rw [← h.2 (hp.normalize ht) (hq.normalize hu) hs,smul_inv_smul₀ ht.ne']

lemma extreme_ray (h : M ∈ (tower A B R).extremePoints ℝ)
    (hp : Cone P) (hq : Cone Q) (he : P+Q = c • M) : P = P.trace.re • M := by
  have hm := cone_of_mem h.1
  have ht (X : Mat (A × (R → B))) (hx : Cone X) : 0 < (X+M).trace.re := by
    rw [trace_add,(tower_density h.1).2,Complex.add_re,Complex.one_re]
    exact add_pos_of_nonneg_of_pos hx.trace_nonneg zero_lt_one
  have hh : P+M+(Q+M) = (c+2) • M := by
    rw [add_smul,two_smul,← he]
    abel
  have hv := extreme_pair h (hp.add hm) (hq.add hm) hh (ht _ hp) (ht _ hq)
  rw [trace_add,(tower_density h.1).2,Complex.add_re,Complex.one_re,add_smul,one_smul] at hv
  exact add_right_cancel hv

end LogRank.PPT.Site
