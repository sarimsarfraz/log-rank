module

public import LogRank.ScaleAlgebra.Cross

/-!
# A cut estimate in the original matrix coordinates
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L U V W T : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype U] [Fintype V] [Fintype W] [Fintype T]

lemma remove_weight (M N : Matrix I J ℝ) (P E : Mat I) (A : Mat J) :
    ip (M * Aᵀ) (P * act E A N) = ip (act (P * E)ᵀ (Aᵀ * A) M) N := by
  rw [act_adjoint,transpose_transpose,act,act,transpose_mul,transpose_transpose,
    ip,ip,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm A]
  simp only [Matrix.mul_assoc,symm_of_psd (gram_psd A)]

lemma remove_aux (M N : Matrix (I × U) (J × V) ℝ) (P E : Mat I) (Q F : Mat J)
    (A : Mat U) (B : Mat V) :
    ip (realign M * (A ⊗ₖ B)ᵀ) ((P ⊗ₖ Q) * realign (act (E ⊗ₖ A) (F ⊗ₖ B) N)) =
      ip (act ((P * E)ᵀ ⊗ₖ (Aᵀ * A)) ((Q * F)ᵀ ⊗ₖ (Bᵀ * B)) M) N := by
  rw [realign_act,remove_weight,← mul_kronecker_mul,kron_trans,kron_trans,
    ← mul_kronecker_mul,← realign_act,ip_realign]

lemma interleave_act (w : Matrix (I × U) (J × V) ℝ) (v : Matrix (K × W) (L × T) ℝ)
    (E : Mat I) (F : Mat J) (E' : Mat K) (F' : Mat L)
    (A : Mat U) (B : Mat V) (A' : Mat W) (B' : Mat T) :
    interleave (realign (act (E ⊗ₖ A) (F ⊗ₖ B) w))
      (realign (act (E' ⊗ₖ A') (F' ⊗ₖ B') v)) =
    realign (act ((E ⊗ₖ E') ⊗ₖ (A ⊗ₖ A')) ((F ⊗ₖ F') ⊗ₖ (B ⊗ₖ B')) (interleave w v)) := by
  rw [← realign_interleave,act,act,act,← interleave_mul,← interleave_mul,
    ← interleave_tr,interleave_kron,interleave_kron]

lemma weighted_cost (w : Matrix (I × U) (J × V) ℝ)
    (E : Mat I) (F : Mat J) (A : Mat U) (B : Mat V) :
    hs2 (realign (act (E ⊗ₖ A) (F ⊗ₖ B) w)) =
      energy w ((Eᵀ * E) ⊗ₖ (Aᵀ * A)) ((Fᵀ * F) ⊗ₖ (Bᵀ * B)) := by
  rw [hs2_realign,act_norm,kron_trans,kron_trans,← mul_kronecker_mul,← mul_kronecker_mul]

/-- Regroup the crossing factors and all remaining factors. Keep the comparison
in bilinear form, so there is no need to invert the full operators on either
part of the cut. -/
theorem crossing_cut {c : ℝ} (hc : 0 ≤ c)
    (G : Matrix ((I × K) × (U × W)) ((J × L) × (V × T)) ℝ)
    (w : Matrix (I × U) (J × V) ℝ) (v : Matrix (K × W) (L × T) ℝ)
    {D : Mat (I × K)} {C : Mat (J × L)}
    {E : Mat I} {F : Mat J} {E' : Mat K} {F' : Mat L}
    {A : Mat U} {B : Mat V} {A' : Mat W} {B' : Mat T}
    (hd : D.PosSemidef) (hh : C.PosSemidef)
    (he : E.PosDef) (hf : F.PosDef) (he' : E'.PosDef) (hf' : F'.PosDef)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (ha' : A'.PosSemidef) (hb' : B'.PosSemidef)
    (hD : MarginalBound D E E') (hC : MarginalBound C F F')
    (hG : ∀ X : Mat (I × K), X.PosSemidef → ∀ Y : Mat (J × L), Y.PosSemidef →
      energy G (X ⊗ₖ (A ⊗ₖ A')) (Y ⊗ₖ (B ⊗ₖ B')) ≤ c * fnorm X * fnorm Y) :
    ip (act (D ⊗ₖ (A ⊗ₖ A')) (C ⊗ₖ (B ⊗ₖ B')) G) (interleave w v)^2 ≤
      c * energy w (E ⊗ₖ A) (F ⊗ₖ B) * energy v (E' ⊗ₖ A') (F' ⊗ₖ B') := by
  let Z := realign G * ((root ha ⊗ₖ root ha') ⊗ₖ (root hb ⊗ₖ root hb'))ᵀ
  let x := realign (act (root he.posSemidef ⊗ₖ root ha) (root hf.posSemidef ⊗ₖ root hb) w)
  let y := realign (act (root he'.posSemidef ⊗ₖ root ha') (root hf'.posSemidef ⊗ₖ root hb') v)
  have hz (X : Mat (I × K)) (hx : X.PosSemidef) (Y : Mat (J × L)) (hy : Y.PosSemidef) :
      probe (Z * Zᵀ) X Y ≤ c * fnorm X * fnorm Y := by
    unfold Z
    rw [density_sq,kron_trans,kron_trans,← mul_kronecker_mul,← mul_kronecker_mul,
      root_gram,root_gram,root_gram,root_gram,probe_density]
    exact hG X hx Y hy
  have ht := product_cut hc Z x y (crossed_product he he' hD)
    (crossed_product hf hf' hC) hz
  unfold Z x y at ht
  rw [interleave_act,remove_aux,crossed_cancel,crossed_cancel,symm_of_psd hd,symm_of_psd hh,
    weighted_cost,weighted_cost,kron_trans,kron_trans,← mul_kronecker_mul,
    ← mul_kronecker_mul] at ht
  simpa only [root_gram] using ht

#print axioms crossing_cut

end LogRank.ScaleAlgebra
