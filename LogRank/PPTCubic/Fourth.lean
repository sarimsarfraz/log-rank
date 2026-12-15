module
public import LogRank.PPTCubic.Inverse
public import LogRank.PPTCubic.Norm

/-!
# Directional bounds from a positive centered fourth-order tensor
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I Y X : Type} [Fintype I] [Fintype Y]
  {u : I → ℝ} {R : Mat (I × I)} {κ : ℝ}

/-- The uncentered contraction is the identity on the free slot. -/
lemma compress_centered [DecidableEq I] (hr : R.IsHermitian) (hm : Middle R)
    (hf : R *ᵥ square u = omega I) :
    (place u)ᴴ * centered R * place u = 1 - ray u := by
  have h₁ : (place u)ᴴ * R * place u = 1 := by
    rw [compression hr hm,hf]
    ext i j
    by_cases he : i = j <;> simp [omega,Matrix.one_apply,he]
  have h₂ : (place u)ᴴ * vecMulVec (omega I) (omega I) * place u = ray u := by
    rw [mul_vecMulVec,vecMulVec_mul]
    have e : (place u)ᴴ *ᵥ omega I = realVec u := by
      ext i
      rw [remove]
      simp [omega,realVec]
    have e' : star (omega I) = omega I := by
      ext p
      simp [omega]
    have h := congrArg star e
    rw [star_mulVec,conjTranspose_conjTranspose,e'] at h
    rw [e,h]
    rfl
  rw [show centered R = R - vecMulVec (omega I) (omega I) from rfl,
    Matrix.mul_sub,Matrix.sub_mul,h₁,h₂]

lemma restrict_factor (hr : R.IsHermitian) (hm : Middle R) (hf : R *ᵥ square u = omega I)
    {Z : Matrix Y (I × I) ℂ} (hZ : Zᴴ * Z = centered R) :
    Bounded (Z * place u) 1 := by
  apply factor_of_energy
  intro w
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (place u)ᴴ,hZ,
    compress_centered hr hm hf,sub_mulVec,one_mulVec,dotProduct_sub,energy,
    Complex.sub_re,Complex.ofReal_re]
  exact sub_le_self _ (Complex.nonneg_iff.mp
    ((posSemidef_iff_dotProduct_mulVec.mp (ray_psd u)).2 w)).1

lemma centered_section (hr : R.IsHermitian) (hm : Middle R) (hf : R *ᵥ square u = omega I)
    {Z : Matrix Y (I × I) ℂ} (hZ : Zᴴ * Z = centered R) (hk : 0 ≤ κ)
    (hK : Op (centered R) κ) : Bounded (sectionAt (centered R) u) (√κ) := by
  have hz : Bounded (Zᴴ * Z) κ := by rw [hZ]; exact hK
  have hb := (hz.factor hk).adjoint.comp (restrict_factor hr hm hf hZ)
  rwa [← Matrix.mul_assoc,hZ,mul_one] at hb

lemma place_mass (hu : UnitVec u) (w : I → ℂ) :
    ∑ p, ‖(place u *ᵥ w) p‖^2 = ∑ i, ‖w i‖^2 := by
  unfold UnitVec at hu
  simp only [Fintype.sum_prod_type,place_apply,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,← Finset.mul_sum,← Finset.sum_mul,hu,one_mul]

lemma correction_section {K : Mat (I × I)} (hu : UnitVec u) (hk : 1 ≤ κ)
    (hb : Bounded (sectionAt K u) (√κ)) :
    Bounded (sectionAt (correction K 1) u) (2*√κ) := by
  intro w
  have hp : 0 ≤ κ := zero_le_one.trans hk
  let v := place u *ᵥ w
  have he : ∑ p : I × I, ‖v p.swap‖^2 = ∑ p, ‖v p‖^2 :=
    Equiv.sum_comp (Equiv.prodComm I I) (fun p => ‖v p‖^2)
  have hs := sum_le_sum (s:=univ) fun p _ => three_terms (v p) (v p.swap) ((K *ᵥ v) p)
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,he,show ∑ p, ‖v p‖^2 = _ from
    place_mass hu w] at hs
  have ht := hb w
  rw [sq_sqrt hp,sectionAt,← mulVec_mulVec] at ht
  have hh := mul_le_mul_of_nonneg_right hk (show 0 ≤ ∑ i, ‖w i‖^2 by positivity)
  rw [sectionAt,← mulVec_mulVec,mul_pow,sq_sqrt hp]
  simp only [correction_action,norm_mul,Complex.ofReal_one,norm_div,norm_one,
    Complex.norm_ofNat,mul_pow,← Finset.mul_sum]
  dsimp only [v] at hs
  linarith only [hs,ht,hh,show 0 ≤ ∑ i, ‖w i‖^2 by positivity]

/-- The full centered norm contributes its square root on occupied slices. -/
theorem of_fourth (hr : R.IsHermitian) (ht : pt R = R) (hm : Middle R)
    {v : X → I → ℝ} (hu : ∀ x, UnitVec (v x))
    (hf : ∀ x, R *ᵥ square (v x) = omega I)
    {Z : Matrix Y (I × I) ℂ} (hZ : Zᴴ * Z = centered R)
    (hk : 1 ≤ κ) (hK : Op (centered R) κ) :
    Witness v (correction (centered R) 1) (2*√κ) := by
  refine ⟨hu,correction_herm hr _,correction_pt ht _,correction_middle hm _,fun x => ?_,fun x => ?_⟩
  · rw [correction_fixes _ (centered_annihilates (hu x) (hf x)),one_smul]
  exact correction_section (hu x) hk (centered_section hr hm (hf x) hZ (zero_le_one.trans hk) hK)

end LogRank.PPT.Cubic
