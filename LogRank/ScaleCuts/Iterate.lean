module
public import LogRank.ScaleCuts.Mean

/-! Iterating the relative estimate over the unfrozen coordinate set. -/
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

lemma error_step (m r δ : ℝ) (n : ℕ) (hm : 1 ≤ m) :
    m * (m^n * (r + n*δ^2)) + δ^2 ≤ m^(n+1) * (r + ((n:ℝ)+1)*δ^2) := by
  have h := le_mul_of_one_le_left (sq_nonneg δ) (one_le_pow₀ (n := n+1) hm)
  rw [pow_succ' m n] at h ⊢
  linarith only [h]

lemma iterate (hr : Relative C L) (hC : 0 ≤ C) (hk : 2 ≤ K) (hd : 1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : (2+D+1/a+log (2*4/δ))^L ≤ log K)
    (hU : (Fintype.card (∀ i, U i):ℝ) ≤ K^D) (z : ∀ i, U i)
    (hA : Small A) (S : Finset I)
    (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : ∀ i ∈ S, Scalar μ K a (fun x => u x i))
    (hc : ∀ i ∉ S, ∀ x y, u x i = u y i) :
    (μ.E fun x => vnorm (A *ᵥ product (u x))^2) ≤
      ((multiplier C D a)^2)^S.card *
        ((Aᵀ*A*independent μ u).trace + S.card*δ^2) := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    rw [energy,frozen_done (fun i => hc i (notMem_empty _)) μ]
    simp
  | @insert j S hj ih =>
    apply (split_slot hr hk hd hδ hδ' ha ha' hL hU z j hA hu
      (hs j (mem_insert_self _ _))).trans
    let m := (multiplier C D a)^2
    have hh (y) (hy : 0 < μ y) :
        (μ.E fun x => vnorm (A *ᵥ product (frozen u j y x))^2) ≤
          m^S.card * ((Aᵀ*A*independent μ (frozen u j y)).trace + S.card*δ^2) := by
      refine ih ?_ ?_ ?_
      · intro x hx i
        dsimp only [frozen]
        split
        · exact hu y hy i
        exact hu x hx i
      · intro i hi
        have he : i ≠ j := fun h => hj (h ▸ hi)
        simpa only [frozen,ite_eq_right he] using hs i (mem_insert_of_mem hi)
      · intro i hi x x'
        by_cases he : i = j
        · simp only [frozen,ite_eq_left he]
        simp only [frozen,ite_eq_right he]
        exact hc i (by simp [he,hi]) _ _
    have hhh := μ.E_mono hh
    rw [Law.E_mul_left,Law.E_add,Law.E_const,freeze_trace] at hhh
    rw [card_insert_of_notMem hj,Nat.cast_succ]
    have hm : 1 ≤ m := one_le_pow₀ (multiplier_ge hC hd ha)
    exact (add_le_add (mul_le_mul_of_nonneg_left hhh (sq_nonneg _)) le_rfl).trans
      (error_step m _ δ _ hm)

end LogRank.ScaleCuts
