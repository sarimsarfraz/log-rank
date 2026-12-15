module

public import LogRank.ScaleTransfer.Update

/-!
# Label-dependent centers

We pack the linear measurements against the normalized columns of
the witness, using one constant coordinate. This controls Euclidean
error in the entire image of the witness with a bound depending only
on the two log dimensions and the signal-to-radius ratio.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G : Type} [Fintype H] [Fintype G] {Z : H × G → ℝ}
  {x y : H → ℝ} {R δ T : ℝ}

def attachR (x : H → ℝ) (a : ℝ) : H ⊕ Unit → ℝ := Sum.elim x (fun _ => a)

lemma attachR_dot (x y : H → ℝ) (a b : ℝ) :
    attachR x a ⬝ᵥ attachR y b = x ⬝ᵥ y + a*b := by
  simp [dotProduct,Fintype.sum_sum_type,attachR]

lemma attachR_norm (x : H → ℝ) (a : ℝ) :
    vnorm (attachR x a)^2 = vnorm x^2 + a^2 := by
  rw [vnorm_sq,vnorm_sq,attachR_dot,sq]

lemma rank_one_apply (x y z : H → ℝ) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

lemma rank_one_small (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) :
    Small (vecMulVec x y) := by
  apply Bound.small
  intro v
  rw [rank_one_apply,vnorm_scale,one_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans
    ((dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) hy))

def centerState (x : H → ℝ) := (1/2:ℝ) • attachR x 1

def centerOp (y : H → ℝ) : Mat (H ⊕ Unit) :=
  vecMulVec (attachR (unitReal y) 0) (attachR 0 1)

lemma centerState_norm (hx : vnorm x ≤ 1) : vnorm (centerState x) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [centerState,vnorm_scale,mul_pow,sq_abs,attachR_norm]
  linarith only [pow_le_pow_left₀ (vnorm_nn _) hx 2]

lemma centerOp_small (y : H → ℝ) : Small (centerOp y) := by
  refine rank_one_small (le_of_sq_le_sq ?_ zero_le_one) (le_of_sq_le_sq ?_ zero_le_one)
  · rw [attachR_norm,zero_pow (by decide),add_zero]
    exact pow_le_pow_left₀ (vnorm_nn _) (unitReal_norm _) _
  rw [attachR_norm,vnorm_zero]
  norm_num

lemma centerOp_quad (x y : H → ℝ) :
    quad (centerOp y) (centerState x) = (x ⬝ᵥ unitReal y)/4 := by
  rw [centerState,quad_scale,centerOp,quad,rank_one_apply,dotProduct_smul,
    smul_eq_mul,attachR_dot,attachR_dot,zero_dotProduct]
  ring

lemma unitReal_eq (y : H → ℝ) : vnorm y • unitReal y = y := by
  by_cases h : vnorm y = 0
  · rw [vnorm_eq_zero.mp h,vnorm_zero,zero_smul]
  rw [unitReal,smul_inv_smul₀ h]

lemma center_close (h : |quad (centerOp y) (centerState x) -
    quad (centerOp y) (centerState (0 : H → ℝ))| ≤ δ) :
    |x ⬝ᵥ y| ≤ 4*δ*vnorm y := by
  rw [centerOp_quad,centerOp_quad,zero_dotProduct,zero_div,sub_zero,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num)] at h
  conv_lhs => rw [← unitReal_eq y]
  rw [dotProduct_smul,smul_eq_mul,abs_mul,abs_of_nonneg (vnorm_nn _),mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (vnorm_nn _)

lemma center_diff (x y u : H → ℝ)
    (h : |quad (centerOp u) (centerState x) - quad (centerOp u) (centerState y)| ≤ δ) :
    |(x-y) ⬝ᵥ u| ≤ 4*δ*vnorm u := by
  apply center_close
  rw [centerOp_quad,centerOp_quad,zero_dotProduct,zero_div,sub_zero,
    sub_dotProduct,sub_div]
  rwa [centerOp_quad,centerOp_quad] at h

def column (Z : H × G → ℝ) (j : G) : H → ℝ := fun i => Z (i,j)

lemma column_sum (Z : H × G → ℝ) :
    ∑ j, vnorm (column Z j)^2 = vnorm Z^2 := by
  simp only [vnorm_sq,dotProduct,column,Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype G] in
lemma slice_column (x : H → ℝ) (Z : H × G → ℝ) (j : G) :
    slice x Z j = x ⬝ᵥ column Z j := rfl

lemma slices_close (hd : 0 ≤ δ)
    (h : ∀ j, |quad (centerOp (column Z j)) (centerState x) -
      quad (centerOp (column Z j)) (centerState y)| ≤ δ) :
    vnorm (slice (x-y) Z) ≤ 4*δ*vnorm Z := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (vnorm_nn _))
  rw [vnorm_sq,dot_sq,mul_pow,← column_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [slice_column,← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (center_diff _ _ _ (h j)) _

abbrev UnitBall (H : Type) [Fintype H] := {x : H → ℝ // vnorm x ≤ 1}

structure Centers (Z : H × G → ℝ) (δ T : ℝ) where
  points : Finset (UnitBall H)
  count : logCard points ≤ T
  cover : ∀ x, vnorm x ≤ 1 → ∃ i : points, vnorm (slice (x-i.val.val) Z) ≤ δ

theorem centers_exist (hT : 100 ≤ T)
    (hH : logCard (H ⊕ Unit) ≤ T) (hG : logCard G ≤ T)
    (hz : vnorm Z ≤ R) (h : 4*(1/T)*R ≤ δ) :
    Nonempty (Centers Z δ (T^10)) := by
  let v := fun u : UnitBall H => centerState u.val
  let A := fun j => centerOp (column Z j)
  have ht : 0 < T := by linarith
  obtain ⟨B,hB,hv⟩ := finite_packing v A hT (le_refl (1/T)) hH hG
    (fun u => centerState_norm u.property) (fun _ => centerOp_small _)
  refine ⟨B,by simpa only [logCard,Fintype.card_coe] using hB,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hv ⟨x,hx⟩
  exact ⟨⟨y,hy⟩,(slices_close (by positivity : 0 ≤ 1/T) he).trans
    ((mul_le_mul_of_nonneg_left hz (by positivity)).trans h)⟩

end LogRank.ScaleTransfer.Coord
