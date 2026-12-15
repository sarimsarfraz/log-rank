module
public import LogRank.TangentFactor.Thin

/-!
# A telescoping bound keeping the contracted norm of each slot
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] {W : I → Type}
  [∀ i, Fintype (W i)] {F : Matrix (∀ i, W i) U ℝ}

abbrev Other (W : I → Type) (i : I) := ∀ j : Rest i, W j.val

def face (F : Matrix (∀ i, W i) U ℝ) (i : I) : Matrix (W i × Other W i) U ℝ :=
  push (Equiv.piSplitAt i W) * F

lemma face_small (h : Small F) (i : I) : Small (face F i) :=
  ((Op.push (Equiv.piSplitAt i W).injective).on_left (Op.of_small h)).small

lemma face_test (F : Matrix (∀ i, W i) U ℝ) (i : I) (x : U → ℝ) (z : W i → ℝ) :
    test (face F i) x z = contract i z (F *ᵥ x) := by
  funext w
  rw [test_apply,face,← mulVec_mulVec]
  exact sum_congr rfl fun _ _ => by rw [push_apply]

lemma face_pair (F : Matrix (∀ i, W i) U ℝ) (i : I) (x : U → ℝ)
    (b : ∀ j, W j → ℝ) :
    test (face F i) x (b i) ⬝ᵥ restProd i b = (F *ᵥ x) ⬝ᵥ product b := by
  rw [test_pair,face,← mulVec_mulVec,dotProduct_comm,mv_dot,dotProduct_comm]
  congr 1
  funext y
  rw [push_tr_apply]
  exact (mul_comm _ _).trans (split_product i b y)

lemma pair_change (F : Matrix (∀ i, W i) U ℝ) (i : I) (x : U → ℝ)
    {b c : ∀ j, W j → ℝ} (hb : ∀ j, vnorm (b j) ≤ 1)
    (he : ∀ j, j ≠ i → b j = c j) :
    |(F *ᵥ x) ⬝ᵥ product b - (F *ᵥ x) ⬝ᵥ product c| ≤
      vnorm (test (face F i) x (b i - c i)) := by
  rw [← face_pair _ i _ b,← face_pair _ i _ c,← restProd_congr i he,← sub_dotProduct]
  have hr : vnorm (restProd i b) ≤ 1 := product_unit (fun j => hb j.val)
  unfold test
  rw [mulVec_sub]
  exact (dot_bound _ _).trans (mul_le_of_le_one_right (vnorm_nn _) hr)

lemma telescope (F : Matrix (∀ i, W i) U ℝ) (x : U → ℝ)
    {b c : ∀ j, W j → ℝ} (hb : ∀ j, vnorm (b j) ≤ 1) (hc : ∀ j, vnorm (c j) ≤ 1) :
    |(F *ᵥ x) ⬝ᵥ product b - (F *ᵥ x) ⬝ᵥ product c| ≤
      ∑ i, vnorm (test (face F i) x (b i - c i)) := by
  suffices ∀ s : Finset I, (∀ j ∉ s, b j = c j) →
      |(F *ᵥ x) ⬝ᵥ product b - (F *ᵥ x) ⬝ᵥ product c| ≤
        ∑ i ∈ s, vnorm (test (face F i) x (b i - c i)) from this univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing b with
  | empty =>
    intro hs
    have he := funext (fun i => hs i (notMem_empty _))
    simp [he]
  | @insert i s hi ih =>
    intro hs
    let w := Function.update b i (c i)
    have hw (j : I) : vnorm (w j) ≤ 1 := by
      by_cases he : j = i
      · subst j; simpa [w] using hc i
      · simpa [w,he] using hb j
    have he (j : I) (hj : j ∉ s) : w j = c j := by
      by_cases he : j = i
      · subst j; simp [w]
      · simpa [w,he] using hs j (by simp [hj,he])
    have hd : ∀ j, j ≠ i → b j = w j :=
      fun _ h => (Function.update_of_ne h _ _).symm
    rw [sum_insert hi]
    refine (abs_sub_le _ ((F *ᵥ x) ⬝ᵥ product w) _).trans (add_le_add ?_ ?_)
    · simpa [w] using pair_change F i x hb hd
    · refine (ih hw he).trans_eq (sum_congr rfl fun j hj => ?_)
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [w,hji]

end LogRank.TangentArity.Prune

