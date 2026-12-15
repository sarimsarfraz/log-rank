module
public import LogRank.DyadicRestrict.Bounds
public import LogRank.DyadicRestrict.Square

/-!
# A quantitative affine restriction for dyadic spectral tilt
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → Bool}
    {r N T : ℕ} {L : ℝ}

/-- The scale count is arbitrary subject to the upper bound on the final time.
The output map gives an explicit parameterization of the affine restriction. -/
theorem restrict_explicit (hG : ∀ x : G, x+x = 0) (hr : 2 ≤ r) (hs : sparsity f ≤ r)
    (hL : 1000 ≤ L) (hl : log (2*(r:ℝ)) ≤ L) (hn : 1 ≤ N)
    (htop : (topTime N:ℝ) ≤ L) (ht : 1 ≤ T) (ht' : (T:ℝ) ≤ 2*L^16) :
    ∃ (J : Type) (_ : AddCommGroup J) (_ : Fintype J) (ι : J →+ G) (x : G),
      Function.Injective ι ∧
      log (Nat.card G:ℝ) - log (Nat.card J:ℝ) ≤ L^100139 * log 2 ∧
      (let g := fun y => f (x + ι y)
       sparsity g ≤ sparsity f ∧
         ∃ v : Law (freq g), Minimum (spectrum g) v N T (1/L^10) ∧
           potential (spectrum g) v N T (1/L^10) ≤ 20 * log (2*(r:ℝ)) ∧
           Regular (spectrum g) v N T L) := by
  have h1 : 1 ≤ L := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have he : 0 ≤ 1/L^10 := by positivity
  have hτ : 0 < 1/(16*L^37) := by positivity
  have hc : 0 ≤ 16*L^37*(L^100100*log 2) := by positivity
  have hfee := fee_budget h1 htop
  obtain ⟨w,hw⟩ := exists_minimum (T := T) (generates_spectrum f) hn he
  obtain ⟨J,hJ,hF,ι,x,hi,hsp,v,hv,hq,hcod⟩ :=
    reach hG hw hn he hτ hc (budget_cover h1)
  refine ⟨J,hJ,hF,ι,x,hi,?_,hsp,v,hv,?_,tests_of_stable hv.pos h1 hn ht ht' hq⟩
  · have hu := hw.bound hr ((card_spectrum f).trans hs) he hfee
    have hzero := mul_nonneg hc (potential_nonneg hv.pos (spectrum (fun y => f (x + ι y))) N T he)
    exact (le_add_of_nonneg_right hzero).trans
      (hcod.trans ((mul_le_mul_of_nonneg_left hu hc).trans (explicit_codim hL hl)))
  · exact hv.bound hr ((card_spectrum _).trans (hsp.trans hs)) he hfee

/-- Specialization to the prescribed terminal walk length and codimension. -/
theorem restrict (hG : ∀ x : G, x+x = 0) (hr : 2 ≤ r) (hs : sparsity f ≤ r)
    (hL : 1000 ≤ L) (hl : log (2*(r:ℝ)) ≤ L) (hn : 1 ≤ N)
    (htop : (topTime N:ℝ) ≤ L) :
    ∃ (J : Type) (_ : AddCommGroup J) (_ : Fintype J) (ι : J →+ G) (x : G),
      Function.Injective ι ∧
      log (Nat.card G:ℝ) - log (Nat.card J:ℝ) ≤ L^200000 * log 2 ∧
      (let g := fun y => f (x + ι y)
       sparsity g ≤ sparsity f ∧
         ∃ v : Law (freq g), Minimum (spectrum g) v N ⌈L^16⌉₊ (1/L^10) ∧
           potential (spectrum g) v N ⌈L^16⌉₊ (1/L^10) ≤ 20 * log (2*(r:ℝ)) ∧
           Regular (spectrum g) v N ⌈L^16⌉₊ L) := by
  have h1 : 1 ≤ L := by linarith
  obtain ⟨ht,ht'⟩ := time_bounds h1
  obtain ⟨J,hJ,hF,ι,x,hi,hcod,hres⟩ := restrict_explicit hG hr hs hL hl hn htop ht ht'
  exact ⟨J,hJ,hF,ι,x,hi,hcod.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h1 (by decide)) (log_nonneg (by norm_num))),hres⟩

end LogRank.Dyadic

#print axioms LogRank.Dyadic.average_gain
#print axioms LogRank.Dyadic.spectrum_floor
#print axioms LogRank.Dyadic.signed_square
#print axioms LogRank.Dyadic.restrict_explicit
#print axioms LogRank.Dyadic.restrict
