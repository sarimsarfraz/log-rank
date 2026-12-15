module
public import LogRank.ScaleModel.Directions

/-! Real matrix realizations of complex multilinear observations. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {U V H Z J I : Type} [Fintype U] [Fintype V] [Fintype H] [Fintype Z] [Fintype J]
  {p q : ℕ} {P R T : ℝ}

omit [Fintype U] in
lemma encode_scale (u : U → ℂ) (r : ℝ) : encode ((r:ℂ) • u) = r • encode u := by
  funext i
  cases i <;> simp [encode]

omit [Fintype U] in
lemma encode_add (u v : U → ℂ) : encode (u+v) = encode u + encode v := by
  funext i
  cases i <;> simp [encode]

omit [Fintype U] in
lemma encode_sub (u v : U → ℂ) : encode (u-v) = encode u - encode v := by
  funext i
  cases i <;> simp [encode]

omit [Fintype U] in
lemma encode_sum (s : Finset I) (u : I → U → ℂ) :
    encode (∑ i ∈ s, u i) = ∑ i ∈ s, encode (u i) := by
  funext i
  cases i <;> simp [encode, Finset.sum_apply, Complex.re_sum, Complex.im_sum]

omit [Fintype U] [Fintype V] in
lemma lift_pair (u : U → ℝ) (v : V → ℝ) :
    lift (prodVec u v) = pair (lift u) (lift v) := by
  funext i
  simp only [lift, prodVec, pair, Complex.ofReal_mul]

omit [Fintype U] in
lemma lift_power (p : ℕ) (u : U → ℝ) : lift (power p u) = cword (fun _ => lift u) := by
  funext i
  simp only [cword_apply, power_apply, lift, Complex.ofReal_prod]

omit [Fintype U] in
lemma cword_add (x y : Fin p → U → ℂ) (t : ℝ) :
    cword (fun i => x i + (t:ℂ) • y i) = ∑ s ∈ (univ : Finset (Fin p)).powerset,
      ((t^s.card:ℝ):ℂ) • cword (fun i => if i ∈ s then y i else x i) := by
  funext w
  simp only [cword_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp_rw [add_comm (x _ _)]
  rw [Finset.prod_add (fun i => (t:ℂ)*y i (w i)) (fun i => x i (w i))]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rhs; rw [← prod_sdiff (subset_univ s), mul_comm]
  rw [prod_mul_distrib, prod_const, Complex.ofReal_pow, mul_assoc]
  congr 2
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]

omit [Fintype U] [Fintype V] in
lemma pair_scale_left (c : ℂ) (u : U → ℂ) (v : V → ℂ) :
    pair (c • u) v = c • pair u v := by
  funext i
  simp [pair, mul_assoc]

omit [Fintype U] [Fintype V] in
lemma pair_sum_left {s : Finset I} (u : I → U → ℂ) (v : V → ℂ) :
    pair (∑ i ∈ s, u i) v = ∑ i ∈ s, pair (u i) v := by
  funext i
  simp only [pair, Finset.sum_apply, Finset.sum_mul]

def observe (B : Matrix Z (Word U q × H) ℂ) (D : Matrix H J ℂ) (v : Fin q → U → ℂ) :
    Matrix (RealSpace Z) J ℝ :=
  blockReal (B * Matrix.of (fun i j => cword v i.1 * D i.2 j))

omit [Fintype Z] in
lemma observe_apply (B : Matrix Z (Word U q × H) ℂ) (D : Matrix H J ℂ)
    (v : Fin q → U → ℂ) (w : J → ℝ) :
    observe B D v *ᵥ w = encode (B *ᵥ pair (cword v) (D *ᵥ lift w)) := by
  rw [observe, blockReal_apply, ← mulVec_mulVec]
  congr 2
  funext i
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, of_apply, pair, mul_assoc, Finset.mul_sum]

omit [Fintype Z] in
lemma observe_scale (B : Matrix Z (Word U q × H) ℂ) (D : Matrix H J ℂ)
    (v : Fin q → U → ℂ) (t : ℝ) :
    observe ((t:ℂ) • B) D v = t • observe B D v := by
  apply Matrix.ext_of_mulVec_single
  intro w
  rw [observe_apply, smul_mulVec, encode_scale, smul_mulVec, observe_apply]

lemma observe_rep {B : Matrix Z (Word U q × H) ℂ} {D : Matrix H J ℂ}
    {C : Fin q → Matrix U V ℂ} (hB : COp B P) (hD : COp D R)
    (hC : ∀ i, COp (C i) T) :
    Rep q (fun v : V → ℝ => observe B D (fun i => C i *ᵥ lift v))
      (P*((2*T)^q*R)) := by
  have ht : COp (ctensor C) ((2*T)^q) := by
    simpa only [prod_const,card_univ,Fintype.card_fin,mul_pow] using
      COp.product (a := fun _ => T) hC
  refine ⟨_, (hB.comp (ht.kron hD)).real,fun v => ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [atPower, slice_apply, blockReal_apply, lift_pair, lift_power, ← mulVec_mulVec,
    kron_pair, observe_apply]
  congr 3
  exact ctensor_apply C (fun _ => lift v)

def slotValues (v : Packed U p → ℝ) : Fin p → U → ℂ :=
  fun i => readSlot U i *ᵥ lift v

lemma slotValues_point (v : Fin p → U → ℂ) (t : ℝ) :
    slotValues (packPoint t v) = v := funext (readSlot_packPoint t v)

lemma slotValues_line (v : Fin p → U → ℂ) (t a : ℝ) (w : Packed U p → ℝ) :
    slotValues (packPoint t v + a • w) = fun i => v i + (a:ℂ) • slotValues w i := by
  have he : lift (packPoint t v + a • w) =
      lift (packPoint t v) + (a:ℂ) • lift w := by
    funext i
    simp [lift]
  funext i
  simp only [slotValues, he, Matrix.mulVec_add, Matrix.mulVec_smul, readSlot_packPoint]


omit [Fintype Z] in
lemma observe_line (A : Coeff p U H Z) (D : Matrix H J ℂ)
    (v : Fin p → U → ℂ) (t a : ℝ) (w : Packed U p → ℝ) :
    observe ((canonical A).map Complex.ofReal) D (slotValues (packPoint t v + a • w)) =
      ∑ s ∈ (univ : Finset (Fin p)).powerset,
        a^s.card • observe (partialMap A s v) D (slotValues w ∘ free s) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [slotValues_line,observe_apply,cword_add,pair_sum_left,mulVec_sum,encode_sum,sum_mulVec]
  refine sum_congr rfl fun s _ => ?_
  rw [pair_scale_left, Matrix.mulVec_smul, encode_scale, smul_mulVec, observe_apply,
    ← opC, ← cslice_apply, cslice_subset, partialMap]

def packedEvaluation (A : Coeff p U H Z) (D : Matrix H J ℂ) (v : Packed U p → ℝ) :
    Matrix (RealSpace Z) J ℝ :=
  (scalarCoord _ ⬝ᵥ v)^p • observe ((canonical A).map Complex.ofReal) D (slotValues v)

lemma packed_rep {A : Coeff p U H Z} {D : Matrix H J ℂ}
    (hA : Op (canonical A) P) (hD : COp D R) :
    Rep (p+p) (packedEvaluation A D) (2^p * (P*((2*(4*(p+1:ℝ)))^p*R))) :=
  (observe_rep hA.lift hD (readSlot_op U)).scalePower (scalarCoord_norm _) rfl

omit [Fintype Z] in
lemma packed_value (A : Coeff p U H Z) (D : Matrix H J ℂ)
    (v : Fin p → U → ℂ) (t : ℝ) (x : J → ℝ) :
    packedEvaluation A D (packPoint t v) *ᵥ x =
      encode (cslice (canonical A) (((t^p:ℝ):ℂ) • cword v) *ᵥ (D *ᵥ lift x)) := by
  rw [packedEvaluation, packPoint_scalar, slotValues_point, smul_mulVec, observe_apply,
    cslice_apply, pair_scale_left, opC_smul, encode_scale]
  rfl

end LogRank.ScaleModel
