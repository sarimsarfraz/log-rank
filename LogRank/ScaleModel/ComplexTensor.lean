module
public import LogRank.ScaleModel.Complex

/-! Complex tensor maps and operator bounds used for the free directions. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {U H Z V J I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V] [Fintype J]
  {P R D : ℝ}

lemma COp.re {A : Matrix Z U ℂ} (h : COp A R) : Op (A.map Complex.re) R := by
  refine ⟨h.nn, fun v => ?_⟩
  have he : A.map Complex.re *ᵥ v = fun i => ((A *ᵥ lift v) i).re := by
    funext i
    simp [mulVec_apply, dotProduct, lift, Complex.re_sum]
  rw [he, ← cnorm_lift v]
  refine le_trans ?_ (h.apply _)
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_parts]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma COp.im {A : Matrix Z U ℂ} (h : COp A R) : Op (A.map Complex.im) R := by
  refine ⟨h.nn, fun v => ?_⟩
  have he : A.map Complex.im *ᵥ v = fun i => ((A *ᵥ lift v) i).im := by
    funext i
    simp [mulVec_apply, dotProduct, lift, Complex.im_sum]
  rw [he, ← cnorm_lift v]
  refine le_trans ?_ (h.apply _)
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_parts]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma COp.sum {A : I → Matrix Z U ℂ} {s : Finset I} {r : I → ℝ}
    (h : ∀ i ∈ s, COp (A i) (r i)) : COp (∑ i ∈ s, A i) (∑ i ∈ s, r i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).nn, fun v => ?_⟩
  rw [sum_mulVec, Finset.sum_mul]
  exact (cnorm_sum _ _).trans (sum_le_sum fun i hi => (h i hi).apply _)

lemma COp.sum_bound {A : I → Matrix Z U ℂ} {s : Finset I}
    (h : ∀ i ∈ s, COp (A i) R) : COp (∑ i ∈ s, A i) (s.card*R) := by
  simpa only [sum_const,nsmul_eq_mul] using COp.sum (r := fun _ => R) h

omit [Fintype Z] [Fintype V] in
lemma kron_pair (A : Matrix Z U ℂ) (B : Matrix V H ℂ) (v : U → ℂ) (u : H → ℂ) :
    (A ⊗ₖ B) *ᵥ pair v u = pair (A *ᵥ v) (B *ᵥ u) := by
  funext a
  simp only [pair,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma COp.kron {A : Matrix Z U ℂ} {B : Matrix V H ℂ}
    (ha : COp A R) (hb : COp B D) : COp (A ⊗ₖ B) (R*D) := by
  refine ⟨mul_nonneg ha.nn hb.nn,fun v => ?_⟩
  let w (i : U) := B *ᵥ (fun j => v (i,j))
  have he (i : Z) (k : V) :
      ((A ⊗ₖ B) *ᵥ v) (i,k) = (A *ᵥ fun j => w j k) i := by
    simp only [w, mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Finset.mul_sum, mul_assoc]
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg ha.nn hb.nn) (cnorm_nn _))
  rw [mul_pow, mul_pow, mul_assoc]
  have hl : ∑ k, cnorm (A *ᵥ fun j => w j k)^2 ≤ R^2 * ∑ k, cnorm (fun j => w j k)^2 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun k _ => ha.square _
  have hr : ∑ j, cnorm (w j)^2 ≤ D^2 * ∑ j, cnorm (fun i => v (j,i))^2 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => hb.square _
  simp only [cnorm_sq] at hl hr
  simp only [cnorm_sq, Fintype.sum_prod_type, he]
  rw [sum_comm]
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [sum_comm]
  exact hr

section Tensor
variable [Fintype I] [DecidableEq I] {F G : I → Type}
  [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]

def ctensor (A : ∀ i, Matrix (G i) (F i) ℂ) : Matrix (∀ i, G i) (∀ i, F i) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

lemma cproduct_norm (v : ∀ i, F i → ℂ) : cnorm (product v) = ∏ i, cnorm (v i) := by
  refine (sq_eq_sq₀ (cnorm_nn _) (prod_nonneg fun i _ => cnorm_nn _)).mp ?_
  rw [← prod_pow]
  simp only [cnorm_sq, product, norm_prod, Fintype.prod_sum, prod_pow]

omit [∀ i, Fintype (G i)] in
lemma ctensor_apply (A : ∀ i, Matrix (G i) (F i) ℂ) (v : ∀ i, F i → ℂ) :
    ctensor A *ᵥ product v = product (fun i => A i *ᵥ v i) := by
  funext x
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, ctensor, of_apply, product]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

omit [∀ i, Fintype (F i)] [∀ i, Fintype (G i)] [DecidableEq I] in
lemma ctensor_real (A : ∀ i, Matrix (G i) (F i) ℝ) :
    ctensor (fun i => (A i).map Complex.ofReal) = (tensorMap A).map Complex.ofReal := by
  ext x y
  simp only [ctensor,tensorMap,of_apply,Matrix.map_apply,Complex.ofReal_prod]

omit [∀ i, Fintype (F i)] [∀ i, Fintype (G i)] [DecidableEq I] in
lemma ctensor_smul (c : I → ℂ) (A : ∀ i, Matrix (G i) (F i) ℂ) :
    ctensor (fun i => c i • A i) = (∏ i, c i) • ctensor A := by
  ext x y
  simp only [ctensor,of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]

omit [∀ i, Fintype (F i)] [∀ i, Fintype (G i)] in
lemma ctensor_add (A B : ∀ i, Matrix (G i) (F i) ℂ) :
    ctensor (fun i => A i + B i) =
      ∑ s ∈ (univ : Finset I).powerset, ctensor (fun i => if i ∈ s then A i else B i) := by
  ext x y
  simp only [ctensor, of_apply, Matrix.sum_apply, Matrix.add_apply]
  rw [Finset.prod_add (fun i => A i (x i) (y i)) (fun i => B i (x i) (y i))]
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_sdiff (subset_univ s), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]

lemma COp.product {A : ∀ i, Matrix (G i) (F i) ℂ} {a : I → ℝ}
    (h : ∀ i, COp (A i) (a i)) :
    COp (ctensor A) (2^Fintype.card I * ∏ i, a i) := by
  let B := fun i => ((A i).map Complex.re).map Complex.ofReal
  let C := fun i => Complex.I • ((A i).map Complex.im).map Complex.ofReal
  have he : A = fun i => B i + C i := by
    funext i
    ext j k
    simp [B,C,mul_comm Complex.I]
  rw [he, ctensor_add]
  have hc : (((univ : Finset I).powerset.card):ℝ) = 2^Fintype.card I := by simp
  rw [← hc]
  refine COp.sum_bound fun s _ => ?_
  let D := fun i => if i ∈ s then (A i).map Complex.re else (A i).map Complex.im
  let c := fun i => if i ∈ s then (1:ℂ) else Complex.I
  have hd : ∀ i, Op (D i) (a i) := fun i => by
    unfold D
    split
    · exact (h i).re
    · exact (h i).im
  have hg : (fun i => if i ∈ s then B i else C i) =
      fun i => c i • (D i).map Complex.ofReal := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi,c,D,B,C]
  have hv : ‖∏ i, c i‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one fun i _ => by by_cases hi : i ∈ s <;> simp [hi,c]
  rw [hg, ctensor_smul, ctensor_real]
  simpa only [hv,one_mul] using (Op.product hd).lift.smul (∏ i, c i)

end Tensor
end LogRank.ScaleModel
