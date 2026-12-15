module
public import LogRank.ScaleCuts.Relative
public import LogRank.ScaleModel.Tensor

/-! Splitting off one coordinate from a heterogeneous product, without increasing either input dimension. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

/-- Store the selected coordinate in the first slot and replace its copy by
a fixed basis index. This is injective even if some coordinates are repeated. -/
def pullSlot (z : ∀ i, U i) (j : I) (w : ∀ i, U i) :
    U j × (∀ i, U i) := (w j, Function.update w j (z j))

omit [Fintype I] [∀ i, Fintype (U i)] in
lemma pullSlot_inj (z : ∀ i, U i) (j : I) : Function.Injective (pullSlot z j) := by
  intro f g h
  funext i
  by_cases he : i = j
  · subst i
    exact congrArg Prod.fst h
  have ht := congrFun (congrArg Prod.snd h) i
  simpa only [pullSlot,Function.update_of_ne he] using ht

def padded (z : ∀ i, U i) (j : I) (v : ∀ i, U i → ℝ) : ∀ i, U i → ℝ :=
  fun i => if i = j then fun k => if k = z i then 1 else 0 else v i

lemma padded_bound (z : ∀ i, U i) (j : I) {v : ∀ i, U i → ℝ}
    (h : ∀ i, vnorm (v i) ≤ 1) : vnorm (product (padded z j v)) ≤ 1 := by
  refine ScaleModel.product_unit fun i => ?_
  unfold padded
  split
  · simp [vnorm,dotProduct]
  exact h i

lemma padded_pull (z : ∀ i, U i) (j : I) (v w : ∀ i, U i → ℝ) :
    (push (pullSlot z j))ᵀ *ᵥ prodVec (v j) (product (padded z j w)) = mixedWord j v w := by
  funext x
  rw [push_tr_apply,prodVec,pullSlot,product,mixedWord,product]
  rw [← mul_prod_erase univ _ (mem_univ j),← mul_prod_erase univ
    (fun i => (if i = j then v i else w i) (x i)) (mem_univ j)]
  simp only [padded,ite_true,Function.update_self]
  rw [one_mul]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hn := (mem_erase.mp hi).1
  simp only [ite_eq_right hn,Function.update_of_ne hn]

/-- Freeze just one slot at an independently chosen label. -/
def frozen (u : X → ∀ i, U i → ℝ) (j : I) (y x : X) : ∀ i, U i → ℝ :=
  fun i => if i = j then u y i else u x i

lemma split_slot (hr : Relative C L) (hk : 2 ≤ K) (hd : 1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : (2+D+1/a+log (2*4/δ))^L ≤ log K)
    (hU : (Fintype.card (∀ i, U i):ℝ) ≤ K^D) (z : ∀ i, U i) (j : I)
    (hA : Small A) (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : Scalar μ K a (fun x => u x j)) :
    (μ.E fun x => vnorm (A *ᵥ product (u x))^2) ≤ (multiplier C D a)^2 *
      (μ.E fun y => μ.E fun x => vnorm (A *ᵥ product (frozen u j y x))^2) + δ^2 := by
  have hj : (Fintype.card (U j):ℝ) ≤ K^D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (Function.update_injective z j))).trans hU
  have hb : Op (A * (push (pullSlot z j))ᵀ) 4 :=
    ((Op.of_small hA).on_right (Op.push (pullSlot_inj z j)).transpose).mono (by norm_num)
  have h := hr hk hd (le_refl 4) ha ha' hδ hδ' hL hj hU hU μ (fun x => u x j)
    (fun x => product (padded z j (u x))) _ hb.bound
    (fun x hx => ⟨hu x hx j,padded_bound z j (hu x hx)⟩) hs
  have he (x y : X) : (A * (push (pullSlot z j))ᵀ) *ᵥ
      prodVec (u y j) (product (padded z j (u x))) = A *ᵥ product (frozen u j y x) := by
    rw [← mulVec_mulVec,padded_pull]
    rfl
  have hf (x : X) : frozen u j x x = u x := by ext; simp [frozen]
  simp only [he,hf] at h
  rw [μ.E_comm μ (fun x y => vnorm (A *ᵥ product (frozen u j y x))^2)] at h
  exact h

end LogRank.ScaleCuts
