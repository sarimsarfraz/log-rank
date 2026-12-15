module
public import LogRank.MixedSampling.Sensitive

/-!
# Sensitive blocks for sparse polynomials taking a bounded number of values

Interpolation is used only to test sensitivity at a single baseline.
The communication protocol keeps the original sparse dictionary.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd.Private
open Finset MixedSampling
open scoped Classical

variable {I : Type} [DecidableEq I] {S : Finset (Finset I)} {c : Finset I → ℝ} {b : ℝ}

private def Sparse (f : Finset I → ℝ) (n : ℕ) : Prop :=
  ∃ (T : Finset (Finset I)) (a : Finset I → ℝ), T.card ≤ n ∧
    ∀ Z, f Z = ∑ s ∈ T with s ⊆ Z, a s

private lemma factor (S : Finset (Finset I)) (c : Finset I → ℝ) (b v a : ℝ) :
    Sparse (fun Z => (value S c b Z - a) / (v-a)) (S.card+1) := by
  let u := fun s => if s ∈ S then c s else 0
  let w := fun s : Finset I => if s = ∅ then b-a else 0
  refine ⟨insert ∅ S,fun s => (u s + w s) / (v-a),card_insert_le ..,fun Z => ?_⟩
  let T := (insert ∅ S).filter fun s => s ⊆ Z
  have hu : (∑ s ∈ T, u s) = ∑ s ∈ S with s ⊆ Z, c s := by
    unfold u
    rw [← sum_filter]
    congr 1
    ext s
    simp only [T,mem_filter,mem_insert]
    tauto
  have hw : (∑ s ∈ T, w s) = b-a := by
    simp [T,w]
  change _ = ∑ s ∈ T, (u s + w s) / (v-a)
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,hu,hw,value]
  ring

private lemma Sparse.mul {f g : Finset I → ℝ} {m n : ℕ}
    (hf : Sparse f m) (hg : Sparse g n) : Sparse (fun Z => f Z * g Z) (m*n) := by
  obtain ⟨S,a,hS,ha⟩ := hf
  obtain ⟨T,b,hT,hb⟩ := hg
  let U := S ×ˢ T
  let u : Finset I × Finset I → Finset I := fun p => p.1 ∪ p.2
  let w : Finset I × Finset I → ℝ := fun p => a p.1 * b p.2
  refine ⟨U.image u,fun s => ∑ p ∈ U with u p = s, w p,card_image_le.trans ?_,fun Z => ?_⟩
  · rw [show U.card = S.card * T.card from card_product ..]
    exact Nat.mul_le_mul hS hT
  rw [sum_fiberwise_eq_sum_filter U _ u w]
  have h : (U.filter fun p => u p ∈ (U.image u).filter (· ⊆ Z)) =
      (S.filter (· ⊆ Z)) ×ˢ (T.filter (· ⊆ Z)) := by
    ext ⟨s,t⟩
    simp only [mem_filter,mem_product]
    constructor
    · rintro ⟨hp,_,hz⟩
      obtain ⟨hs,ht⟩ := mem_product.mp hp
      obtain ⟨hl,hr⟩ := union_subset_iff.mp hz
      exact ⟨⟨hs,hl⟩,ht,hr⟩
    rintro ⟨⟨hs,hl⟩,ht,hr⟩
    have hp : (s,t) ∈ U := mem_product.mpr ⟨hs,ht⟩
    exact ⟨hp,mem_image_of_mem _ hp,union_subset hl hr⟩
  change f Z * g Z = _
  rw [h,sum_product,ha,hb,sum_mul_sum]

private lemma expansion (S : Finset (Finset I)) (c : Finset I → ℝ) (b v : ℝ)
    (R : Finset ℝ) :
    Sparse (fun Z => ∏ a ∈ R, (value S c b Z - a) / (v-a)) ((S.card+1)^R.card) := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨{∅},fun _ => 1,by simp,fun Z => ?_⟩
    dsimp only
    rw [sum_filter,sum_singleton,prod_empty,ite_eq_left (empty_subset _)]
  | @insert a R ha ih =>
    simp only [prod_insert ha,card_insert_of_notMem ha,pow_succ']
    exact (factor S c b v a).mul ih

/-- A column-dependent finite range suffices, even when the range
is specified just on subsets of a single input. -/
theorem range_sensitive {B : Type} [Fintype B] [Nonempty B] {d q m : ℕ}
    {Z T : Finset I} {R : Finset ℝ} (A : B → Finset I) (hS : S.card + 1 ≤ 2^d)
    (hr : R.card ≤ q) (hZ : Z ⊆ T) (hA : ∀ j, A j ⊆ T)
    (hv : ∀ U ⊆ T, value S c b U ∈ R)
    (hs : ∀ j, value S c b (Z ∪ A j) ≠ value S c b Z)
    (ha : ∀ i, (univ.filter fun j => i ∈ A j).card ≤ 1)
    (hm : 4 * m ≤ Fintype.card B) : m ≤ (d*q)^2 := by
  let v := value S c b Z
  obtain ⟨U,g,hU,he⟩ := expansion S c b v (R.erase v)
  have hcard : U.card ≤ 2^(d*q) := by
    rw [pow_mul]
    exact hU.trans ((Nat.pow_le_pow_left hS _).trans
      (Nat.pow_le_pow_right (by positivity) ((card_erase_le ..).trans hr)))
  have h0 (W : Finset I) (hw : value S c b W ∈ R) (hn : value S c b W ≠ v) :
      value U g 0 W = 0 := by
    rw [value,zero_add,← he]
    exact prod_eq_zero (mem_erase.mpr ⟨hn,hw⟩) (by rw [sub_self,zero_div])
  have h1 (W : Finset I) (hw : value S c b W = v) : value U g 0 W = 1 := by
    rw [value,zero_add,← he]
    dsimp only
    rw [hw]
    exact prod_eq_one fun a ha => div_self (sub_ne_zero.mpr (mem_erase.mp ha).1.symm)
  refine sensitive U g 0 Z T A hcard hZ hA ?_ ?_ ha (by simpa)
  · intro W hw
    by_cases heq : value S c b W = v
    · exact .inr (h1 W heq)
    exact .inl (h0 W (hv W hw) heq)
  intro j
  rw [h0 _ (hv _ (union_subset hZ (hA j))) (hs j),h1 Z rfl]
  norm_num

end LogRank.MixedAnd.Private
