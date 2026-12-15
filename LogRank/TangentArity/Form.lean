module
public import LogRank.TangentArity.Gather
public import LogRank.TangentArity.Section

/-! A polynomial tested against a free tensor and one repeated low direction. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}

open Transport

def form (f : (A → I) → ℂ) (T R : Finset A)
    (z : I → ℂ) (w : Words I R → ℂ) (y : Words I (T∪R)ᶜ → ℂ) :=
  f ⬝ᵥ (fun a => ((∏ i ∈ T, z (a i)) * w (trim R a)) * y (trim (T∪R)ᶜ a))

def divide (I : Type) (T R : Finset A) (a : Words I (T∪R)) : Words I T × Words I R :=
  (fun i => a ⟨i.val,mem_union_left _ i.property⟩, fun i => a ⟨i.val,mem_union_right _ i.property⟩)

omit [Fintype A] [Fintype I] [DecidableEq I] in
lemma divide_injective (I : Type) (T R : Finset A) : Function.Injective (divide I T R) := by
  intro a b h
  funext i
  rcases mem_union.mp i.property with ht|hr
  · exact congrFun (congrArg Prod.fst h) ⟨i.val,ht⟩
  · exact congrFun (congrArg Prod.snd h) ⟨i.val,hr⟩

omit [Fintype A] [DecidableEq I] in
lemma divide_norm {z : I → ℂ} {w : Words I R → ℂ} (hz : cnorm z ≤ 1) (hw : cnorm w ≤ 1) :
    cnorm (pair (word z) w ∘ divide I T R) ≤ 1 := by
  let v : Words I T → ℂ := word z
  have hv : cnorm v ≤ 1 := cprod_one (T:=↥T) (V:=fun _ => I) (v:=fun _ => z) fun _ => hz
  have h₀ : cnorm (pair v w) ≤ 1 := by
    rw [cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) hw).trans hv
  refine le_trans ?_ h₀
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_sq,cnorm_sq]
  have hh := sum_le_univ_sum_of_nonneg (s:=univ.image (divide I T R))
    (f:=fun x => ‖pair v w x‖^2) (fun _ => sq_nonneg _)
  rwa [sum_image (divide_injective I T R).injOn] at hh

omit [Fintype I] [DecidableEq I] in
lemma divide_value (T R : Finset A) (z : I → ℂ) (w : Words I R → ℂ) (a : A → I) :
    (pair (word z) w ∘ divide I T R) ((cutWords I (T∪R) a).1) =
      (∏ i ∈ T, z (a i)) * w (trim R a) :=
  congrArg (· * w (trim R a)) (prod_coe_sort T (fun i => z (a i)))

omit [DecidableEq I] in
lemma form_norm {z : I → ℂ} {w : Words I R → ℂ} (hz : cnorm z ≤ 1) (hw : cnorm w ≤ 1)
    (f : (A → I) → ℂ) (y : Words I (T∪R)ᶜ → ℂ) :
    ‖form f T R z w y‖ ≤ cnorm f * cnorm y := by
  let v := pair (word z) w ∘ divide I T R
  have he (a : A → I) :
      ((∏ i ∈ T, z (a i)) * w (trim R a)) * y (trim (T∪R)ᶜ a) =
        (pair v y ∘ cutWords I (T∪R)) a := by
    rw [← divide_value]
    rfl
  unfold form
  simp_rw [he]
  refine (cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (cnorm_nn f))
  rw [cnorm_comp,cnorm_pair]
  exact mul_le_of_le_one_left (cnorm_nn _) (divide_norm hz hw)

lemma form_coarse {z : I → ℂ} {w : Words I R → ℂ} (hz : cnorm z ≤ 1) (hw : cnorm w ≤ 1)
    (F : Matrix (A → I) I ℝ) (v : I → ℝ) (y : Words I (T∪R)ᶜ → ℝ) :
    ‖form (lift (F *ᵥ v)) T R z w (lift y)‖ ≤
      vnorm ((contractY (Words I (T∪R)) y * cutMatrix F (T∪R)) *ᵥ v) := by
  let b := pair (word z) w ∘ divide I T R
  have he := extract_complex F (T∪R) id y v b
  have hi : push (id : Words I (T∪R) → Words I (T∪R)) = 1 := by
    ext x z
    simp [push,Matrix.one_apply,eq_comm]
  rw [extract,hi,Matrix.one_mul] at he
  have ha : form (lift (F *ᵥ v)) T R z w (lift y) =
      lift ((contractY (Words I (T∪R)) y * cutMatrix F (T∪R)) *ᵥ v) ⬝ᵥ b := by
    rw [he,form]
    congr 1
    funext a
    rw [← divide_value]
    rfl
  rw [ha]
  refine (cs _ _).trans ?_
  rw [cnorm_lift]
  exact mul_le_of_le_one_right (vnorm_nn _) (divide_norm hz hw)



omit [DecidableEq I] in
lemma form_parts {z : I → ℂ} {w : Words I R → ℂ}
    {f : (A → I) → ℂ} {y : Words I (T∪R)ᶜ → ℂ} {r : ℝ}
    (h : ∀ b, ‖form f T R z w (lift (axisPart y b))‖ ≤ r) :
    ‖form f T R z w y‖ ≤ 2*r := by
  have he : form f T R z w y = ∑ b, unitPhase b * form f T R z w (lift (axisPart y b)) := by
    simp only [form,dotProduct,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    have hh := congrFun (axisPart_sum y) (trim (T ∪ R)ᶜ a)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [← hh,mul_sum,mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,unitPhase_norm,one_mul]
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (h true) (h false)

omit [DecidableEq I] in
lemma form_lip {z : I → ℂ} {w : Words I R → ℂ} (hz : cnorm z ≤ 1) (hw : cnorm w ≤ 1)
    (f : (A → I) → ℂ) (y y' : Words I (T∪R)ᶜ → ℂ) :
    ‖form f T R z w y‖ ≤ ‖form f T R z w y'‖ + cnorm f * cnorm (y-y') := by
  have he : form f T R z w y - form f T R z w y' = form f T R z w (y-y') := by
    simp only [form,← dotProduct_sub,Pi.sub_apply,mul_sub,Pi.sub_def]
  refine (norm_le_norm_sub_add _ (form f T R z w y')).trans ?_
  rw [he,add_comm]
  exact add_le_add le_rfl (form_norm hz hw _ _)

lemma form_group {δ r : ℝ} {x : X} {y : Words I (T∪R)ᶜ → ℝ} {z : I → ℂ} {w : Words I R → ℂ}
    (h : Disjoint T R)
    (ha : Paired u (extract F (T∪R) (gather (T:=T) u₀ i₀ R) y) δ r x)
    (hy : vnorm y ≤ 1) (hz : Diffuse u F δ z) (hw : cnorm w ≤ 1) :
    ‖form (lift (F *ᵥ u.v x)) T R z w (lift y)‖ ≤ r := by
  let v := fun i => pair z (attach u₀ i₀ w i)
  have hv (i) : cnorm (v i) ≤ 1 := by
    rw [show v i = pair z _ from rfl,cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) (attach_unit _ _ _ hw)).trans hz.1
  have he := ha v hv (fun i b => (gather_safe h u₀ i₀ i).mean (gather_inj _ _ _) u₀ hy hz
    (attach_unit _ _ _ hw) b)
  rw [extract_complex] at he
  simp only [v,gather_pair] at he
  exact he

end LogRank.TangentArity.Cut
