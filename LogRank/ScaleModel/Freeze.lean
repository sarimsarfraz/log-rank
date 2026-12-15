module
public import LogRank.ScaleModel.Many

/-! Mean estimates for complex multilinear products, with one factor frozen at a time. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X U H Z I : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  {μ : Law X} {a b R : ℝ} {u : X → U → ℂ} {v : X → H → ℂ}

def CSpread (μ : Law X) (u : X → U → ℂ) (a : ℝ) :=
  Spread μ (fun x => encode (u x) - mean μ (fun x => encode (u x))) (a^2)

lemma bilinear_mean {A : Matrix Z (U × H) ℝ} (ha : Op A R)
    (h : CSpread μ u a) (hv : CBdd μ v b) (ha' : 0 ≤ a) (hb : 0 ≤ b) :
    cnorm (cmean μ (fun x => cslice A (u x) *ᵥ v x) -
      cslice A (cmean μ u) *ᵥ cmean μ v) ≤ (R*4)*(a*b) := by
  have ht := ha.bilinear.eval (Spread.mean_product h ha' hv.encode hb)
  rw [← centered_product,Matrix.mulVec_sub,← mean_matrix] at ht
  simp only [bilinear_apply,← encode_cmean] at ht
  rw [← encode_norm,encode_sub]
  exact ht

omit [Fintype U] in
lemma cmean_const (μ : Law X) (z : U → ℂ) : cmean μ (fun _ => z) = z := by
  funext i
  rw [cmean,← Finset.sum_mul,← Complex.ofReal_sum,μ.total,Complex.ofReal_one,one_mul]

lemma cnorm_triangle (u v w : U → ℂ) :
    cnorm (u-w) ≤ cnorm (u-v)+cnorm (v-w) := by
  simpa only [← encode_norm,encode_sub] using vnorm_triangle (encode u) (encode v) (encode w)

lemma cproduct_bound {v : ∀ i, T i → ℂ} (hv : ∀ i, cnorm (v i) ≤ b) :
    cnorm (product v) ≤ b^Fintype.card I := by
  rw [cproduct_norm]
  simpa only [prod_const,card_univ] using prod_le_prod₀
    (s := univ) (f := fun i => cnorm (v i)) (g := fun _ => b)
    (fun _ _ => cnorm_nn _) (fun i _ => hv i)

lemma cproduct_unit {v : ∀ i, T i → ℂ} (hv : ∀ i, cnorm (v i) ≤ 1) :
    cnorm (product v) ≤ 1 := (cproduct_bound hv).trans (by rw [one_pow])

lemma cproduct_first (i : I) (v : ∀ j, T j → ℂ) :
    cslice (push (Equiv.piSplitAt i T).symm) (v i) *ᵥ restProd i v = product v := by
  funext x
  rw [cslice_apply,opC_push]
  change v i (x i) * restProd i v (fun j : Rest i => x j.val) = _
  rw [mul_comm,split_product]

lemma freeze_slot (f g : X → ∀ i, T i → ℂ) (i : I)
    (he : ∀ x j, j ≠ i → f x j = g x j)
    (hm : ∀ x, g x i = cmean μ (fun x => f x i))
    (hu : ∀ x, 0 < μ x → ∀ i, cnorm (f x i) ≤ 1)
    (hs : CSpread μ (fun x => f x i) a) (ha : 0 ≤ a) :
    cnorm (cmean μ (fun x => product (f x)) - cmean μ (fun x => product (g x))) ≤ 4*a := by
  let A := push (Equiv.piSplitAt i T).symm
  let w := fun x => restProd i (f x)
  have hw : CBdd μ w 1 := fun x hx => cproduct_unit (fun j => hu x hx j.val)
  have h := bilinear_mean (Op.push (Equiv.piSplitAt i T).symm.injective) hs hw ha zero_le_one
  have h1 (x : X) : cslice A (f x i) *ᵥ w x = product (f x) := cproduct_first i _
  have h2 (x : X) : cslice A (cmean μ (fun x => f x i)) *ᵥ w x = product (g x) := by
    rw [← hm x,← cproduct_first i (g x)]
    unfold w
    rw [restProd_congr i (he x)]
  rw [cmean_map] at h
  unfold A at h1 h2
  simpa only [h1,h2,mul_one,one_mul] using h


lemma cmean_product {f : X → ∀ i, T i → ℂ}
    (hf : ∀ x, 0 < μ x → ∀ i, cnorm (f x i) ≤ 1)
    (hs : ∀ i, CSpread μ (fun x => f x i) a) (ha : 0 ≤ a) :
    cnorm (cmean μ (fun x => product (f x)) -
      product (fun i => cmean μ (fun x => f x i))) ≤ Fintype.card I*(4*a) := by
  let w := fun i => cmean μ (fun x => f x i)
  let g := fun s : Finset I => fun x i => if i ∈ s then f x i else w i
  have hw (i : I) : cnorm (w i) ≤ 1 :=
    CBdd.mean (f := fun x => f x i) (fun x hx => hf x hx i)
  have h (s : Finset I) :
      cnorm (cmean μ (fun x => product (g s x)) - product w) ≤ s.card*(4*a) := by
    induction s using Finset.induction_on with
    | empty => simp [g,cmean_const,cnorm_zero]
    | @insert i s hi ih =>
      refine (cnorm_triangle _ (cmean μ (fun x => product (g s x))) _).trans ?_
      have hh : cnorm (cmean μ (fun x => product (g (insert i s) x)) -
          cmean μ (fun x => product (g s x))) ≤ 4*a := by
        refine freeze_slot _ _ i ?_ ?_ ?_ ?_ ha
        · intro x j hj
          simp [g,hj]
        · intro x
          simp [g,hi,w]
        · intro x hx j
          unfold g
          split
          · exact hf x hx j
          · exact hw j
        · simpa only [g,mem_insert_self,ite_true] using hs i
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact add_le_add ih hh
  simpa only [g,mem_univ,ite_true,card_univ] using h univ

end LogRank.ScaleModel
