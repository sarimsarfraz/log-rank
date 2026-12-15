module
public import LogRank.ScaleModel.Freeze

/-! Partial application and telescoping bounds for tensor products. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {I U H V Z : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype H]
  [Fintype V] [Fintype Z] {T : I → Type} [∀ i, Fintype (T i)] {R δ : ℝ}

def cfixLeft (u : U → ℂ) (H : Type) : Matrix (U × H) H ℂ :=
  Matrix.of fun i j => if i.2=j then u i.1 else 0

omit [Fintype U] in
lemma cfixLeft_apply (u : U → ℂ) (v : H → ℂ) :
    cfixLeft u H *ᵥ v = pair u v := by
  funext i
  simp [cfixLeft,pair,mulVec_apply,dotProduct]

lemma cfixLeft_op (u : U → ℂ) (H : Type) [Fintype H] :
    COp (cfixLeft u H) (cnorm u) :=
  ⟨cnorm_nn _,fun v => by rw [cfixLeft_apply,cnorm_pair]⟩

def pin (v : ∀ i, T i → ℂ) (i : I) : Matrix (∀ i, T i) (T i) ℂ :=
  (push (toLast T i).symm).map Complex.ofReal * cfixLeft (restProd i v) (T i)

lemma pin_apply (v : ∀ i, T i → ℂ) (i : I) :
    pin v i *ᵥ v i = product v := by
  rw [pin,← mulVec_mulVec,cfixLeft_apply]
  exact cproduct_last _ _

lemma pin_of_eq (i : I) {v w : ∀ i, T i → ℂ} (h : ∀ j, j ≠ i → v j = w j) :
    pin v i *ᵥ w i = product w := by
  rw [pin,restProd_congr i h]
  exact pin_apply w i

lemma pin_op {v : ∀ i, T i → ℂ} (hv : ∀ i, cnorm (v i) ≤ R)
    (hr : 1 ≤ R) (i : I) : COp (pin v i) (R^Fintype.card I) := by
  apply COp.mono ((Op.push (toLast T i).symm.injective).lift.comp
    (cfixLeft_op (restProd i v) (T i)))
  rw [one_mul]
  have h : cnorm (restProd i v) ≤ R^Fintype.card (Rest i) :=
    cproduct_bound fun j => hv j.val
  exact h.trans (pow_le_pow_right₀ hr (Fintype.card_subtype_le _))

lemma product_gap {v w : ∀ i, T i → ℂ} (hv : ∀ i, cnorm (v i) ≤ R)
    (hw : ∀ i, cnorm (w i) ≤ R) (hd : ∀ i, cnorm (v i-w i) ≤ δ) (hr : 1 ≤ R) :
    cnorm (product v-product w) ≤ Fintype.card I*(R^Fintype.card I*δ) := by
  let f := fun s : Finset I => fun i => if i ∈ s then v i else w i
  have h (s : Finset I) :
      cnorm (product (f s) - product w) ≤ s.card*(R^Fintype.card I*δ) := by
    induction s using Finset.induction_on with
    | empty => simp [f,cnorm_zero]
    | @insert i s hi ih =>
      have h1 : pin (f s) i *ᵥ v i = product (f (insert i s)) := by
        have he (j : I) (hj : j ≠ i) : f s j = f (insert i s) j := by simp [f,hj]
        simpa only [f,mem_insert_self,ite_true] using pin_of_eq i he
      have h2 : pin (f s) i *ᵥ w i = product (f s) := by
        simpa only [f,ite_eq_right hi] using pin_apply (f s) i
      have hb (j : I) : cnorm (f s j) ≤ R := by
        unfold f
        split
        · exact hv _
        · exact hw _
      have ht := (pin_op hb hr i).eval (hd i)
      rw [Matrix.mulVec_sub,h1,h2] at ht
      refine (cnorm_triangle _ (product (f s)) _).trans ?_
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact add_le_add ih ht
  simpa only [f,mem_univ,ite_true,card_univ] using h univ

def tensorEncode (I Z : Type) [Fintype I] [Fintype Z] :
    Matrix (RealSpace (I → Z)) (I → RealSpace Z) ℝ :=
  blockReal (ctensor (fun _ : I => decode Z))

omit [Fintype Z] [DecidableEq I] in
lemma lift_product (v : I → Z → ℝ) :
    lift (product v) = product (fun i => lift (v i)) := by
  funext x
  simp [lift,product,Complex.ofReal_prod]

lemma tensorEncode_apply (v : I → Z → ℂ) :
    tensorEncode I Z *ᵥ product (fun i => encode (v i)) = encode (product v) := by
  unfold tensorEncode
  rw [blockReal_apply,lift_product,ctensor_apply]
  simp only [decode_encode]

lemma tensorEncode_op (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] :
    Op (tensorEncode I Z) (4^Fintype.card I) := by
  have h := COp.product (a := fun _ : I => 2) (fun _ => decode_op Z)
  apply h.real.mono
  rw [prod_const,card_univ,← mul_pow]
  norm_num

end LogRank.ScaleModel
