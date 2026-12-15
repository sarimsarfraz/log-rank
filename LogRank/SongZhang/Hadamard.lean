module
public import LogRank.SongZhang.Least
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Schur products, powers, and entrywise exponentials. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι]

def mask (d : X → ℝ) (A : Mat X) : Mat X := Matrix.of fun x y => d x * A x y * d y

omit [Fintype X] in
lemma mask_apply (d : X → ℝ) (A : Mat X) (x y : X) :
    mask d A x y = d x * A x y * d y := rfl

lemma mask_eq (d : X → ℝ) (A : Mat X) [DecidableEq X] :
    mask d A = (diagonal d)ᵀ * A * diagonal d := by
  ext x y
  rw [mask_apply,diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma Dom.mask {A B : Mat X} (h : Dom A B) (d : X → ℝ) :
    Dom (Gram.mask d A) (Gram.mask d B) := by
  rw [mask_eq,mask_eq]
  exact h.compress _

lemma mask_psd (d : X → ℝ) {A : Mat X} (h : A.PosSemidef) : (mask d A).PosSemidef := by
  rw [mask_eq]
  exact psd_compress h _

lemma quad_mask (d : X → ℝ) (A : Mat X) (v : X → ℝ) :
    quad (mask d A) v = quad A (fun x => d x * v x) := by
  rw [mask_eq,quad_compress]
  exact congrArg _ (funext (mulVec_diagonal d v))

omit [Fintype X] in
lemma mask_mask (d e : X → ℝ) (A : Mat X) :
    mask d (mask e A) = mask (fun x => d x * e x) A := by
  ext x y
  simp only [mask_apply]
  ring

lemma pair_psd {A B : Mat X} (h : A.PosSemidef) (k : B.PosSemidef) :
    (A ⊙ B).PosSemidef := by
  have eq : A ⊙ B = ∑ i, mask ((root h).row i) B := by
    ext x y
    rw [hadamard_apply,← congrFun (congrFun (root_gram h) x) y,Matrix.mul_apply,Finset.sum_mul,
      Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [mask_apply,transpose_apply,row_apply]
    ring
  rw [eq]
  exact posSemidef_sum _ fun i _ => mask_psd _ k

lemma Dom.pair_right {A B C : Mat X} (h : Dom A B) (k : C.PosSemidef) :
    Dom (A ⊙ C) (B ⊙ C) := by
  have eq (D : Mat X) : D ⊙ C = ∑ i, Gram.mask ((root k).row i) D := by
    ext x y
    rw [hadamard_apply,← congrFun (congrFun (root_gram k) x) y,Matrix.mul_apply,Finset.mul_sum,
      Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [mask_apply,transpose_apply,row_apply]
    ring
  rw [eq,eq]
  exact Dom.sum _ fun i _ => h.mask _

lemma Dom.pair_left {A B C : Mat X} (h : Dom A B) (k : C.PosSemidef) :
    Dom (C ⊙ A) (C ⊙ B) := by
  rw [hadamard_comm,hadamard_comm C B]
  exact h.pair_right k

def pwr (A : Mat X) (m : ℕ) : Mat X := Matrix.of fun x y => (A x y)^m

omit [Fintype X] in
lemma pwr_apply (A : Mat X) (m : ℕ) (x y : X) : pwr A m x y = (A x y)^m := rfl

omit [Fintype X] in
lemma pwr_add (A : Mat X) (m n : ℕ) : pwr A (m+n) = pwr A m ⊙ pwr A n := by
  ext x y
  rw [hadamard_apply,pwr_apply,pwr_apply,pwr_apply,pow_add]

omit [Fintype X] in
lemma pwr_one (A : Mat X) : pwr A 1 = A := by ext; rw [pwr_apply,pow_one]

omit [Fintype X] in
lemma pwr_zero (A : Mat X) : pwr A 0 = projector (fun _ => 1) := by
  ext
  rw [pwr_apply,pow_zero,projector,vecMulVec_apply,one_mul]

lemma pwr_psd {A : Mat X} (h : A.PosSemidef) (m : ℕ) : (pwr A m).PosSemidef := by
  induction m with
  | zero => rw [pwr_zero]; exact posSemidef_projector _
  | succ m ih => rw [pwr_add,pwr_one]; exact pair_psd ih h

lemma Dom.pwr {A B : Mat X} (h : Dom A B) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (m : ℕ) : Dom (Gram.pwr A m) (Gram.pwr B m) := by
  induction m with
  | zero => rw [pwr_zero,pwr_zero]; exact Dom.refl _
  | succ m ih =>
    rw [pwr_add,pwr_add,pwr_one,pwr_one]
    exact (ih.pair_right ha).trans (h.pair_left (pwr_psd hb _))

def box (A : Mat X) (a : ℝ) : Mat X := Matrix.of fun x y => exp (a * A x y)

def coeff (a : ℝ) (m : ℕ) := a^m / (m.factorial:ℝ)

lemma coeff_nn {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : 0 ≤ coeff a m := by
  unfold coeff
  positivity

lemma box_series (A : Mat X) (a : ℝ) (v : X → ℝ) :
    HasSum (fun m : ℕ => quad (coeff a m • pwr A m) v) (quad (box A a) v) := by
  simp only [quad,mulVec,dotProduct]
  refine hasSum_sum fun x _ => HasSum.mul_left _ (hasSum_sum fun y _ => HasSum.mul_right _ ?_)
  simp only [box,of_apply,Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun n => ?_
  rw [Matrix.smul_apply,smul_eq_mul,coeff,pwr_apply,mul_pow,div_mul_eq_mul_div]

lemma box_bound {A : Mat X} (h : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a)
    (s : Finset ℕ) : Dom (∑ m ∈ s, coeff a m • pwr A m) (box A a) := by
  intro v
  have H := box_series A a v
  rw [quad_sum,← H.tsum_eq]
  exact H.summable.sum_le_tsum _ fun i _ =>
    quad_nonneg ((pwr_psd h i).smul (coeff_nn ha i)) _

lemma box_single {A : Mat X} (h : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a)
    (m : ℕ) : Dom (coeff a m • pwr A m) (box A a) := by
  simpa only [sum_singleton] using box_bound h ha {m}

omit [Fintype X] in
lemma box_symm {A : Mat X} (h : A.PosSemidef) (a : ℝ) : (box A a)ᵀ = box A a := by
  ext x y
  have t := congrFun (congrFun (symm_of_psd h) x) y
  simp only [transpose_apply] at t
  simp only [transpose_apply,box,of_apply,t]

lemma box_psd {A : Mat X} (h : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (box A a).PosSemidef := by
  apply psd_of_quad (box_symm h _)
  intro v
  exact le_trans (quad_nonneg ((pwr_psd h 0).smul (coeff_nn ha 0)) _)
    (box_single h ha 0 v)

def gram (z : X → ι → ℝ) : Mat X := Matrix.of fun x y => z x ⬝ᵥ z y

omit [Fintype X] in
lemma gram_apply (z : X → ι → ℝ) (x y : X) : gram z x y = z x ⬝ᵥ z y := rfl

omit [Fintype X] in
lemma psd_gram (z : X → ι → ℝ) : (gram z).PosSemidef := cogram_psd (Matrix.of z)

lemma quad_gram_vec (z : X → ι → ℝ) (v : X → ℝ) :
    quad (gram z) v = (∑ x, v x • z x) ⬝ᵥ (∑ x, v x • z x) := by
  simp only [quad,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct]
  refine sum_congr rfl fun x _ => ?_
  change v x * ∑ y, gram z x y * v y = _
  simp only [gram_apply,mul_comm,dotProduct_comm]

end LogRank.SongZhang.Gram
