module
public import LogRank.PPTPacking.Quadratic

/-!
# A centered fourth moment as an interpolation certificate
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X : Type} [Fintype I] {u : X → I → ℝ} {κ : ℝ}

/-- A bound for the operator norm of a complex matrix. -/
def Op (A : Mat I) (κ : ℝ) := ∀ v, ∑ i, ‖(A *ᵥ v) i‖^2 ≤ κ^2 * ∑ i, ‖v i‖^2

lemma three_terms (a b c : ℂ) :
    ‖a+b-c‖^2 ≤ 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
  have h := (norm_sub_le (a+b) c).trans (add_le_add_left (norm_add_le a b) _)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h',sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

lemma correction_contract {K : Mat (I × I)} (hk : 1 ≤ κ) (hK : Op K κ) :
    Contraction (correction K (1/(2*κ))) := by
  intro v
  have hp : 0 < κ := zero_lt_one.trans_le hk
  have he : ∑ p : I × I, ‖v p.swap‖^2 = ∑ p, ‖v p‖^2 :=
    Equiv.sum_comp (Equiv.prodComm I I) (fun p => ‖v p‖^2)
  have hs := sum_le_sum (s:=univ) (fun p _ => three_terms (v p) (v p.swap) ((K *ᵥ v) p))
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,he] at hs
  have hh := hK v
  have hd := mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n:=2))
    (show 0 ≤ ∑ p, ‖v p‖^2 by positivity)
  have hb : ∑ p, ‖v p + v p.swap - (K *ᵥ v) p‖^2 ≤
      (4*κ)^2 * ∑ p, ‖v p‖^2 := by
    nlinarith only [hh,hd,hs,show 0 ≤ ∑ p, ‖v p‖^2 by positivity]
  have hn : ‖((1/(2*κ):ℝ):ℂ)/2‖ = 1/(4*κ) := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),Complex.norm_ofNat]
    ring
  simp only [correction_action,norm_mul,hn,mul_pow,← Finset.mul_sum]
  rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity : 0 < (4*κ)^2)]
  exact hb

/-- An arbitrary symmetric fourth-order tensor reproducing the prescribed
squares is enough. The centered operator need not be positive. -/
theorem of_fourth {R : Mat (I × I)} (hr : R.IsHermitian)
    (ht : pt R = R) (hm : Middle R) (hu : ∀ x, UnitVec (u x))
    (hv : ∀ x, R *ᵥ square (u x) = omega I) (hk : 1 ≤ κ) (hb : Op (centered R) κ) :
    Interpolates u (1/(2*κ)) := by
  have ht' := correction_contract hk hb
  exact of_squares ⟨correction_herm hr _,ht',by rw [correction_pt ht]; exact ht'⟩
    (correction_middle hm _) fun x => correction_fixes _ (centered_annihilates (hu x) (hv x))

end LogRank.PPT.Packing
