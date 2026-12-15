module
public import LogRank.TangentArity.Expand

/-!
# Splitting Taylor terms along one coordinate
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut.Taylor
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open ScaleTransfer.Coord Entropy.Law Prune Transport
open scoped Classical Matrix Kronecker ComplexOrder

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {R T U : Finset A} {i : A} {w : Words I R → ℂ} {x y z : I → ℂ} {a b : ℝ}

def blend (U : Finset A) (x y : I → ℂ) (i : A) := if i ∈ U then x else y

def term (f : (A → I) → ℂ) (R T U : Finset A) (w : Words I R → ℂ)
    (x y z : I → ℂ) :=
  ∑ v, f v * ((∏ j ∈ T, z (v j)) * w (trim R v) *
      ∏ j ∈ (T ∪ R)ᶜ, blend U x y j (v j))

omit [DecidableEq I] in
lemma term_empty (f : (A → I) → ℂ) (R T : Finset A) (w : Words I R → ℂ) (x y z : I → ℂ) :
    term f R T ∅ w x y z = form f T R z w (word y) := by
  unfold term form dotProduct
  refine sum_congr rfl fun v _ => ?_
  have h : word y (trim (T ∪ R)ᶜ v) = ∏ j ∈ (T ∪ R)ᶜ, y (v j) :=
    prod_coe_sort _ (fun j => y (v j))
  simp [blend, h]

lemma term_start (f : (A → I) → ℂ) (R : Finset A) (w : Words I R → ℂ) (x y z : I → ℂ) :
    term f R ∅ Rᶜ w x y z = jet f R x ⬝ᵥ w := by
  rw [Transport.jet, part_test, term, empty_union]
  refine sum_congr rfl fun v _ => ?_
  have he : (∏ j ∈ Rᶜ, blend Rᶜ x y j (v j)) = ∏ j ∈ Rᶜ, x (v j) :=
    prod_congr rfl fun j hj => by rw [blend, ite_eq_left hj]
  rw [he, prod_empty]
  ring

omit [DecidableEq I] in
lemma term_step (f : (A → I) → ℂ) (w : Words I R → ℂ) (z : I → ℂ)
    (hx : x = (a:ℂ) • y + (b:ℂ) • z) (hi : i ∈ (T ∪ R)ᶜ) (hu : i ∉ U) :
    term f R T (insert i U) w x y z =
      (a:ℂ) * term f R T U w x y z + (b:ℂ) * term f R (insert i T) U w x y z := by
  have hit : i ∉ T := fun ht => mem_compl.mp hi (mem_union_left _ ht)
  have hc : (insert i T ∪ R)ᶜ = (T ∪ R)ᶜ.erase i := by
    ext j
    simp only [mem_erase, mem_compl, mem_union, mem_insert]
    tauto
  unfold term
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have h :
      (∏ j ∈ (T ∪ R)ᶜ.erase i, blend (insert i U) x y j (v j)) =
        ∏ j ∈ (T ∪ R)ᶜ.erase i, blend U x y j (v j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [blend, (mem_erase.mp hj).1]
  have hx' : x (v i) = (a:ℂ) * y (v i) + (b:ℂ) * z (v i) := congrFun hx (v i)
  rw [prod_insert hit, hc, ← mul_prod_erase _ (fun j => blend (insert i U) x y j (v j)) hi,
    ← mul_prod_erase _ (fun j => blend U x y j (v j)) hi, h,
    show blend (insert i U) x y i = x by simp [blend],
    show blend U x y i = y by simp [blend, hu], hx']
  ring

/-- On reaching the cutoff, merge all remaining factors into the free test tensor. -/
def unpack (I : Type) (h : Disjoint T R) (v : Words I Tᶜ) :
    Words I R × Words I (T ∪ R)ᶜ :=
  (fun i => v ⟨i.val,mem_compl.mpr fun ht => disjoint_left.mp h ht i.property⟩,
   fun i => v ⟨i.val,mem_compl.mpr fun ht => mem_compl.mp i.property (mem_union_left _ ht)⟩)

omit [Fintype I] [DecidableEq I] in
lemma unpack_injective (h : Disjoint T R) : Function.Injective (unpack I h) := by
  intro u v huv
  funext i
  by_cases hi : i.val ∈ R
  · exact congrFun (congrArg Prod.fst huv) ⟨i.val,hi⟩
  · exact congrFun (congrArg Prod.snd huv) ⟨i.val,mem_compl.mpr fun e =>
      (mem_union.mp e).elim (mem_compl.mp i.property) hi⟩

lemma term_cut {f : (A → I) → ℂ} {S Z : ℝ} {p : ℕ} (h : Disjoint T R)
    (hT : T.card = p) (hr : Remainder f p S Z z)
    (hw : cnorm w ≤ 1) (hx : cnorm x ≤ 1) (hy : cnorm y ≤ 1) (U : Finset A) :
    ‖term f R T U w x y z‖ ≤ Z / S^(2*T.card) := by
  let g : Words I (T ∪ R)ᶜ → ℂ :=
    product (I:=↥((T ∪ R)ᶜ)) (W:=fun _ => I) (fun i => blend U x y i.val)
  have hg : cnorm g ≤ 1 := by
    refine cprod_one (V:=fun _ : ↥((T ∪ R)ᶜ) => I) (v:=fun i => blend U x y i.val) fun i => ?_
    unfold blend
    split <;> assumption
  let w' := pair w g ∘ unpack I h
  have hw' : cnorm w' ≤ 1 := by
    have h₀ : cnorm (pair w g) ≤ 1 := by
      rw [cnorm_pair]
      exact (mul_le_of_le_one_right (cnorm_nn _) hg).trans hw
    refine le_trans ?_ h₀
    apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_sq,cnorm_sq]
    have hh := sum_le_univ_sum_of_nonneg (s:=univ.image (unpack I h))
      (f:=fun v => ‖pair w g v‖^2) (fun _ => sq_nonneg _)
    rwa [sum_image (unpack_injective h).injOn] at hh
  have he : term f R T U w x y z = form f T Tᶜ z w' (fun _ => 1) := by
    unfold term form dotProduct
    refine sum_congr rfl fun v _ => ?_
    have hv : w' (trim Tᶜ v) = w (trim R v) * ∏ j ∈ (T ∪ R)ᶜ, blend U x y j (v j) :=
      congrArg (w (trim R v) * ·) (prod_coe_sort (T ∪ R)ᶜ (fun j => blend U x y j (v j)))
    simp only [hv, mul_one, mul_assoc]
  rw [he]
  exact hr T hT w' hw'

end LogRank.TangentArity.Cut.Taylor
