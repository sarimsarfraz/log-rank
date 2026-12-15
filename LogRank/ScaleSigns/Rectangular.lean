module
public import LogRank.ScaleSigns.Bound
public import LogRank.ScaleModel.Operator

/-! Finite rectangular random-sign bound by a symmetric dilation. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

open ScaleModel
variable {F : S → Matrix I J ℝ}

def dilate (A : Matrix I J ℝ) := fromBlocks 0 A Aᵀ 0

omit [Fintype I] [Fintype J] in
lemma dilate_symm (A : Matrix I J ℝ) : (dilate A)ᵀ = dilate A := by
  simp [dilate,fromBlocks_transpose]

lemma energy (A : Matrix I J ℝ) (x : I ⊕ J → ℝ) :
    quad (dilate A ^ 2) x =
      (A *ᵥ (x ∘ Sum.inr)) ⬝ᵥ (A *ᵥ (x ∘ Sum.inr)) +
      (Aᵀ *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (Aᵀ *ᵥ (x ∘ Sum.inl)) := by
  rw [show dilate A ^ 2 = (dilate A)ᵀ * dilate A by rw [dilate_symm,sq],quad_gram]
  simp [dilate,fromBlocks_mulVec,sumElim_dotProduct_sumElim]

def SquareSum (F : S → Matrix I J ℝ) (c : ℝ) :=
  ∀ v, ∑ s, vnorm (F s *ᵥ v)^2 ≤ c * vnorm v^2

lemma dilated_dom (hf : SquareSum F c) (ht : SquareSum (fun s => (F s)ᵀ) c) :
    Dom (∑ s, (dilate (F s))^2) (c • (1 : Mat (I ⊕ J))) := by
  intro x
  have h := add_le_add (hf (x ∘ Sum.inr)) (ht (x ∘ Sum.inl))
  have he : x ⬝ᵥ x = (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) + (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) := by
    rw [add_comm]
    simp [dotProduct,Fintype.sum_sum_type]
  simp only [quad_sum,quad_smul,quad_one,energy,Finset.sum_add_distrib,he,mul_add]
  simpa only [vnorm_sq] using h

omit [Fintype I] [Fintype J] in
lemma series_dilate (b : S → Bool) :
    series (fun s => dilate (F s)) b = dilate (series F b) := by
  ext (i|i) (j|j) <;> simp [series,dilate,Matrix.sum_apply]

lemma restrict_dilation {B : Matrix I J ℝ} (hc : 0 ≤ c)
    (hd : Dom ((dilate B)ᵀ * dilate B) (c • (1 : Mat (I ⊕ J)))) :
    Op B (√c) := by
  refine ⟨sqrt_nonneg _,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (sqrt_nonneg _) (vnorm_nn _)),mul_pow,sq_sqrt hc,vnorm_sq]
  have h := hd (Sum.elim 0 v)
  rw [quad_gram,quad_smul,quad_one] at h
  simpa [dilate,fromBlocks_mulVec,sumElim_dotProduct_sumElim] using h

/-- An explicit pointwise squared norm envelope with a dimension-logarithmic mean. -/
theorem khintchine (hc : 0 < c) (hf : SquareSum F c)
    (ht : SquareSum (fun s => (F s)ᵀ) c)
    (hp : 1 ≤ p) (hi : (Fintype.card I : ℝ) + Fintype.card J ≤ 4^p) :
    ∃ B : (S → Bool) → ℝ, (∀ b, 0 ≤ B b ∧ Op (series F b) (√(B b))) ∧
      (signs S).E B ≤ 32*p*c := by
  obtain ⟨B,h,hb⟩ := symmetric_bound (F := fun s => dilate (F s))
    (fun _ => dilate_symm _) hc (dilated_dom hf ht) hp
    (by simpa only [Fintype.card_sum,Nat.cast_add] using hi)
  refine ⟨B,fun b => ⟨(h b).1,restrict_dilation (h b).1 ?_⟩,hb⟩
  simpa only [series_dilate] using (h b).2

end LogRank.ScaleSigns
