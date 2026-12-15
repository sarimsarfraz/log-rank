module
public import LogRank.PPTCubic.Gate

/-!
# A padded unit state and the resulting cubic pairing
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I : Type} [Fintype I] {w z : I → ℝ}

def padded (w : I → ℝ) : Option I → ℝ := fun i =>
  match i with
  | none => 1/2
  | some j => w j / 2

def pad (I : Type) : Option I → ℝ := fun i => if i = none then 1 else 0

lemma padded_bound (hw : ∑ i, w i^2 ≤ 1) : ∑ i, padded w i^2 ≤ 1 := by
  rw [Fintype.sum_option]
  simp only [padded,div_pow,← Finset.sum_div]
  linarith only [hw]

lemma pad_unit (I : Type) [Fintype I] : UnitVec (pad I) := by
  simp [UnitVec,pad]

def packet (hw : ∑ i, w i^2 ≤ 1) : State (Option I) where
  A := ray (padded w) + (1 - ∑ i, padded w i^2) • ray (pad I)
  psd := (ray_psd _).add ((ray_psd _).smul (sub_nonneg.mpr (padded_bound hw)))
  tr := by
    rw [trace_add,trace_smul,ray_trace,ray_trace,
      show ∑ i, pad I i ^ 2 = 1 from pad_unit I,Complex.real_smul]
    push_cast
    ring

lemma packet_first (hw : ∑ i, w i^2 ≤ 1) (i : I) :
    (packet hw).A none (some i) = (w i:ℂ)/4 := by
  simp [packet,ray_apply,pad,padded]
  ring

lemma packet_second (hw : ∑ i, w i^2 ≤ 1) (i : I) :
    (packet hw).A (some i) none = (w i:ℂ)/4 := by
  simp [packet,ray_apply,pad,padded]
  ring

lemma packet_both (hw : ∑ i, w i^2 ≤ 1) (i j : I) :
    (packet hw).A (some i) (some j) = (w i:ℂ)*w j/4 := by
  simp [packet,ray_apply,pad,padded]
  ring

lemma gate_formula {D : Matrix (I × I) I ℂ} (hd : ∀ i j k, D (i,j) k = D (i,k) j)
    (hc : ∀ i j k, D (i,j) k = D (j,k) i)
     (hw : ∑ i, w i^2 ≤ 1) (hz : ∑ i, z i^2 ≤ 1) :
    score (gate D) (packet hw) (packet hz) =
    ((realVec w ⬝ᵥ Dᴴ *ᵥ square z).re)/8 := by
  simp only [score,trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_option,gate,Matrix.of_apply,kroneckerMap_apply,packet_first,packet_second,
    packet_both,zero_mul,sum_const_zero,zero_add,add_zero]
  rw [sum_comm]
  simp only [Complex.add_re,realVec,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,
    Finset.mul_sum,Complex.re_sum,← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply,hd i k j,hc i j k]
  simp [square,Complex.mul_re,Complex.mul_im]
  ring

lemma gate_score {D : Matrix (I × I) I ℂ} (hd : ∀ i j k, D (i,j) k = D (i,k) j)
    (hc : ∀ i j k, D (i,j) k = D (j,k) i)
    (hw : ∑ i, w i^2 ≤ 1) (hz : ∑ i, z i^2 ≤ 1)
    {t : ℝ} (he : Dᴴ *ᵥ square z = t • realVec z) :
    score (gate D) (packet hw) (packet hz) = t * (∑ i, w i * z i) / 8 := by
  rw [gate_formula hd hc,he,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
  simp only [realVec,dotProduct,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re]

end LogRank.PPT.Cubic
