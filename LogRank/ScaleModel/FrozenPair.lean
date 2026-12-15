module
public import LogRank.ScaleModel.Joint

/-! Stability of each subtracted term under a fresh law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts

variable {I X Z U H : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  [Fintype U] [Fintype H] {p : ℕ} {μ : Law X} {P S B D a : ℝ}

omit [Fintype U] [Fintype H] in
lemma pair_sub_right (u : U → ℂ) (v w : H → ℂ) :
    pair u (v-w) = pair u v - pair u w := by
  funext i
  exact mul_sub _ _ _

lemma fixed_low_gap {A : Matrix Z (H × U) ℝ} (h : Op A D)
    {v : H → ℂ} (hv : cnorm v ≤ 1) {u y : U → ℂ} (hu : cnorm (u-y) ≤ a) :
    cnorm (opC A (pair v u) - opC A (pair v y)) ≤ D*a := by
  rw [opC,opC,← Matrix.mulVec_sub,← pair_sub_right]
  apply h.lift.eval
  rw [cnorm_pair]
  exact (mul_le_of_le_one_left (cnorm_nn _) hv).trans hu

lemma mixedWord_unit {W : I → Type} [∀ i, Fintype (W i)]
    {u v : ∀ i, W i → ℂ} (hu : ∀ i, cnorm (u i) ≤ 1) (hv : ∀ i, cnorm (v i) ≤ 1)
    (i : I) : cnorm (mixedWord i u v) ≤ 1 := by
  apply cproduct_unit
  intro j
  split
  · exact hu _
  · exact hv _

namespace Channel
variable {T : I → Channel Z p}
  {u : X → ∀ i, (T i).Low → ℂ} {w : X → ∀ i, (T i).H → ℂ}
  {v : ∀ i, (T i).H → ℂ} {c : (∀ i, (T i).Low) → ℂ}

def values (T : I → Channel Z p)
    (u : X → ∀ i, (T i).Low → ℂ) (w : X → ∀ i, (T i).H → ℂ) (i : I) (x : X) :=
  (T i).output (u x i) (w x i)

def kept (T : I → Channel Z p) (μ : Law X)
    (u : X → ∀ i, (T i).Low → ℂ) (w : X → ∀ i, (T i).H → ℂ) (i : I) (x : X) :=
  (T i).output (cmean μ (fun y => u y i)) (w x i)

def paired (T : I → Channel Z p)
    (c : (∀ i, (T i).Low) → ℂ) (v w : ∀ i, (T i).H → ℂ) (i : I) :=
  opC (joint T) (pair (mixedWord i w v) c)

def newPaired (T : I → Channel Z p) (μ : Law X)
    (u : X → ∀ i, (T i).Low → ℂ) (w : X → ∀ i, (T i).H → ℂ) (x : X) (i : I) :=
  pin (fun j => cmean μ (values T u w j)) i *ᵥ kept T μ u w i x

def drift (n : ℕ) (D B a : ℝ) :=
  D^n*(a+n*(4*a)) + n*(B^n*(B*a+(D*4)*(a*1)))

omit [Fintype I] [DecidableEq I] in
lemma output_gap (hA : ∀ i, Op (T i).matrix D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, CSpread μ (fun x => u x i) a)
    (hv : ∀ i, cnorm (v i - cmean μ (fun x => w x i)) ≤ a)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (i : I) :
    cnorm ((T i).output (cmean μ (fun x => u x i)) (v i) -
      cmean μ (values T u w i)) ≤ B*a+(D*4)*(a*1) := by
  apply (cnorm_triangle _ ((T i).output (cmean μ (fun x => u x i))
    (cmean μ (fun x => w x i))) _).trans
  refine add_le_add ?_ ?_
  · rw [output,output,← Matrix.mulVec_sub]
    exact (cslice_mean_op hB (fun x hx => (hu x hx i).bound)).eval (hv i)
  · rw [cnorm_sub_comm]
    exact bilinear_mean (hA i) (hs i) (hw i) ha zero_le_one

lemma paired_gap (hA : ∀ i, Op (T i).matrix D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, CSpread μ (fun x => u x i) a)
    (hb : ∀ i, cnorm (v i) ≤ 1)
    (hv : ∀ i, cnorm (v i - cmean μ (fun x => w x i)) ≤ a)
    (hc : cnorm (c - cmean μ (fun x => product (u x))) ≤ a)
    (hB : 1 ≤ B) (ha : 0 ≤ a) (x : X) (hx : 0 < μ x) (i : I) :
    cnorm (paired T c v (w x) i - newPaired T μ u w x i) ≤ drift (Fintype.card I) D B a := by
  let m := fun j => cmean μ (fun x => u x j)
  have h0 : cnorm (c-product m) ≤ a+Fintype.card I*(4*a) :=
    (cnorm_triangle _ _ _).trans (add_le_add hc
      (cmean_product (fun x hx i => (hu x hx i).unit) hs ha))
  have h1 := fixed_low_gap (joint_op hA) (mixedWord_unit (fun j => hw j x hx) hb i) h0
  have hi : mixedWord i (w x) v = product (fun j => if j=i then w x j else v j) := by
    apply congrArg product
    funext j
    by_cases hj : j=i <;> simp only [hj,ite_true]
  conv at h1 => lhs; arg 1; rhs; rw [hi,joint_applyC]
  refine (cnorm_triangle _ _ _).trans (add_le_add h1 ?_)
  let f := fun j => (T j).output (m j) (if j=i then w x j else v j)
  let g := fun j => if j=i then kept T μ u w j x else cmean μ (values T u w j)
  have hgh (j : I) (hj : j ≠ i) : cmean μ (values T u w j) = g j := by simp [g,hj]
  have he := pin_of_eq i hgh
  rw [show g i = kept T μ u w i x by simp [g]] at he
  rw [newPaired,he]
  refine product_gap (v := f) (w := g) ?_ ?_ ?_ hB
  · intro j
    apply output_mean (fun x hx => hu x hx j) (zero_le_one.trans hB)
    split
    · exact hw j x hx
    · exact hb _
  · intro j
    unfold g
    split
    · exact output_mean (fun x hx => hu x hx j) (zero_le_one.trans hB) (hw j x hx)
    · exact (output_bdd (fun x hx => hu x hx j) (hw j)).mean
  · intro j
    by_cases hj : j=i
    · subst j
      simp only [f,g,ite_true,kept,m,sub_self,cnorm_zero]
      have := (hA i).nn
      positivity
    · simp only [f,g,ite_eq_right hj]
      exact output_gap hA hu hw hs hv (zero_le_one.trans hB) ha j

end Channel
end LogRank.ScaleModel
