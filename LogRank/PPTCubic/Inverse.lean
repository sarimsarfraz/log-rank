module
public import LogRank.PPTCubic.Slope

/-!
# An exact cubic inverse on each projective chart
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X : Type} [Fintype I] {c u : I → ℝ} {T : Mat (I × I)} {B : ℝ}

lemma sectionAt_symm (h : pt T = T) (c : I → ℝ) (i j k : I) :
    sectionAt T c (i,j) k = sectionAt T c (i,k) j := by
  rw [sectionAt_apply,sectionAt_apply]
  refine sum_congr rfl fun l _ => congrArg (· * (c l:ℂ)) ?_
  exact congrFun (congrFun h (i,k)) (l,j)

lemma compression (ht : T.IsHermitian) (hm : Middle T) (c : I → ℝ) :
    (place c)ᴴ * T * place c = Matrix.of fun i j => conj ((T *ᵥ square c) (i,j)) := by
  ext i j
  rw [Matrix.mul_assoc]
  change ((place c)ᴴ *ᵥ (fun p => sectionAt T c p j)) i = _
  rw [remove]
  simp only [sectionAt_apply,Fintype.sum_prod_type,Matrix.of_apply,Matrix.mulVec,dotProduct,
    map_sum,map_mul,square,Finset.mul_sum,Complex.conj_ofReal]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have he : conj (T (i,j) (k,l)) = T (k,l) (i,j) := ht.apply _ _
  rw [he,hm k i l j]
  ring

omit [Fintype I] in
lemma swap_last (hm : Middle T) (hp : pt T = T) (i j k l : I) :
    T (i,j) (k,l) = T (i,j) (l,k) := by
  rw [hm i j k l,hm i j l k]
  exact congrFun (congrFun hp (i,l)) (j,k)

lemma tensor_comm (hm : Middle T) (hp : pt T = T) (c u : I → ℝ) :
    T *ᵥ tensor c u = T *ᵥ tensor u c := by
  ext ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,tensor,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    rw [swap_last hm hp i j l k,mul_comm (c l:ℂ)]

lemma mixed (ht : T.IsHermitian) (hm : Middle T) (hf : T *ᵥ square c = square c)
    (u : I → ℝ) :
    (sectionAt T c)ᴴ *ᵥ tensor c u = angle c u • realVec c := by
  have he : (place c)ᴴ * T * place c = ray c := by
    rw [compression ht hm,hf]
    ext i j
    simp only [Matrix.of_apply,ray_apply,square,map_mul,Complex.conj_ofReal]
  rw [sectionAt,conjTranspose_mul,ht.eq,← place_real,mulVec_mulVec,he]
  ext i
  simp only [Matrix.mulVec,dotProduct,ray_apply,realVec,angle,Pi.smul_apply,
    Complex.real_smul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
  exact sum_congr rfl fun j _ => by ring

lemma section_square (ht : T.IsHermitian) (hf : T *ᵥ square u = square u)
    (c : I → ℝ) :
    (sectionAt T c)ᴴ *ᵥ square u = angle c u • realVec u := by
  rw [sectionAt,conjTranspose_mul,ht.eq,← mulVec_mulVec,hf,remove_square]
  rfl

lemma slope_square (c u : I → ℝ) :
    square (slope c u) = ((angle c u)⁻¹)^2 • square u + square c -
      (angle c u)⁻¹ • tensor c u - (angle c u)⁻¹ • tensor u c := by
  ext p
  simp only [square,slope,tensor,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  push_cast
  ring

/-- On a chart centered at c the section recovers the slope from its square. -/
lemma inverse_slope (ht : T.IsHermitian) (hm : Middle T) (hp : pt T = T)
    (hc : UnitVec c) (hf : T *ᵥ square c = square c) (hg : T *ᵥ square u = square u)
    (ha : angle c u ≠ 0) :
    (sectionAt T c)ᴴ *ᵥ square (slope c u) = realVec (slope c u) := by
  have hm' : (sectionAt T c)ᴴ *ᵥ tensor u c = angle c u • realVec c := by
    rw [sectionAt,conjTranspose_mul,ht.eq,← mulVec_mulVec,tensor_comm hm hp]
    simpa only [sectionAt,conjTranspose_mul,ht.eq,← mulVec_mulVec] using mixed ht hm hf u
  rw [slope_square]
  simp only [mulVec_sub,mulVec_add,mulVec_smul,section_square ht hf,section_square ht hg,
    mixed ht hm hf,hm',show angle c c = 1 from hc.inner]
  ext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,realVec,slope]
  push_cast
  have h := Complex.ofReal_ne_zero.mpr ha
  field_simp
  ring

lemma inverse_scaled (ht : T.IsHermitian) (hm : Middle T) (hp : pt T = T)
    (hc : UnitVec c) (hf : T *ᵥ square c = square c) (hg : T *ᵥ square u = square u)
    (ha : angle c u ≠ 0) (R : ℝ) :
    (sectionAt T c)ᴴ *ᵥ square (scaled c u R) =
      (1/(2*R):ℝ) • realVec (scaled c u R) := by
  have he : square (scaled c u R) = (1/(2*R):ℝ)^2 • square (slope c u) := by
    ext i
    simp only [square,scaled,Pi.smul_apply,Complex.real_smul]
    push_cast
    ring
  rw [he,mulVec_smul,inverse_slope ht hm hp hc hf hg ha]
  ext i
  simp only [Pi.smul_apply,Complex.real_smul,realVec,scaled]
  push_cast
  ring

end LogRank.PPT.Cubic
