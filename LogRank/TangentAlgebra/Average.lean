module

public import LogRank.TangentAlgebra.SampleError

/-!
# Averaging the first tensor slots and retaining parallel permutations
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {A W V Y : Type}

lemma SymmetricRows.right [Fintype V] {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    (B : Matrix V Y ℝ) : SymmetricRows (F * B) := by
  intro x y σ
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by rw [h]

lemma SymmetricRows.unscale {F : Matrix (A → W) V ℝ} {z : ℝ}
    (hz : z ≠ 0) (h : SymmetricRows (z • F)) : SymmetricRows F := by
  intro x y σ
  exact mul_left_cancel₀ hz (h x y σ)

variable [Fintype A] [DecidableEq A]

def ParallelRows (B : Matrix ((A → W) × (A → W)) Y ℝ) :=
  ∀ p, rotate (shuffle W (parallel p)) B = B

omit [Fintype A] [DecidableEq A] in
lemma parallel_input [Fintype V] {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    (L : Matrix Y (V × V) ℝ) : ParallelRows (liftPair F L) := by
  intro p
  have he : rotate (shuffle W (parallel p)) (F ⊗ₖ F) = F ⊗ₖ F := by
    apply rotate_eq
    intro x y
    rw [shuffle_parallel,kron_entry,kron_entry,h,h]
  rw [liftPair,rotate_mul,he]

variable [Fintype W] [Fintype Y]

/-- Permutations within the old and new pairs of copies drop out. -/
lemma to_exchange {C B : Matrix ((A → W) × (A → W)) Y ℝ}
    (hc : ParallelRows C) (hb : ParallelRows B) (σ : Equiv.Perm (A ⊕ A)) :
    ∃ S : Finset A, ip C (rotate (shuffle W σ) B) =
      ip C (rotate (shuffle W (exchange S)) B) := by
  have h₁ (τ : Equiv.Perm (A ⊕ A)) (p) :
      rotate (shuffle W (τ * parallel p)) B = rotate (shuffle W τ) B := by
    ext x y
    rw [rotate_apply,rotate_apply,shuffle_mul]
    exact congrArg (fun X => X (shuffle W τ x) y) (hb p)
  have h₂ (τ : Equiv.Perm (A ⊕ A)) (p) :
      ip C (rotate (shuffle W (parallel p * τ)) B) = ip C (rotate (shuffle W τ) B) := by
    have he : rotate (shuffle W (parallel p * τ)) B =
        rotate (shuffle W (parallel p)) (rotate (shuffle W τ) B) := by
      ext x y
      rw [rotate_apply,rotate_apply,rotate_apply,shuffle_mul]
    rw [he,← ip_via (shuffle W (parallel p)) (Equiv.refl Y) C (rotate (shuffle W τ) B)]
    exact congrArg (fun X => ip X _) (hc p).symm
  obtain ⟨S,p,q,he⟩ := exchange_normal σ
  exact ⟨S,by rw [← h₁ σ p,he,h₂]⟩

lemma average_parallel {d P : ℝ} (hp : (2:ℝ)^(Fintype.card A + Fintype.card A) ≤ P)
    (g : Equiv.Perm (A ⊕ A) → ℝ) (h : ∀ σ, -d ≤ g σ)
    (hg : ∀ p, 1/16 ≤ g (parallel p) + d) :
    1/(16*P) - d ≤ (Fintype.card (Equiv.Perm (A ⊕ A)):ℝ)⁻¹ * ∑ σ, g σ := by
  have hh := sum_injection parallel_injective (g := fun σ => g σ + d)
    (fun σ => neg_le_iff_add_nonneg.mp (h σ))
  have hu := (sum_le_sum (s := univ) fun p _ => hg p).trans hh
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hu
  have hc := parallel_count (Equiv.refl (A ⊕ A))
  rw [Fintype.card_sum] at hc
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have ht := hc.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  have hv := (div_le_iff₀ hP).mpr (ht.trans_eq (mul_comm _ _))
  rw [le_inv_mul_iff₀ (by positivity)]
  rw [div_eq_mul_inv] at hv
  rw [one_div,mul_inv]
  linarith only [hu,hv]

variable {a : ℕ} {M : ℝ}

lemma average_loss (ha : 1 ≤ a) (M : ℝ) :
    1/(size a M)^5 + 4/(base a M)^8 ≤ 1/(32*base a M) := by
  have hm := size_base a M
  have hb := base_large ha M
  have hp : 0 < base a M := by linarith
  have hx : 160 ≤ base a M ^ 4 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hb 4
    norm_num at ht
    linarith
  calc
    _ ≤ 1 / (base a M)^5 + 4/(base a M)^5 := by
      exact add_le_add (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hm _))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (base_one _ _) (by norm_num)))
    _ = 5 / (base a M)^5 := by ring
    _ ≤ _ := by field_simp; linarith

lemma merge_average
    (C B : Matrix ((Fin a → W) × (Fin a → W)) Y ℝ) :
    ip (merge W a a * C) (push (appendEquiv W a a) * B) =
      (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)) : ℝ)⁻¹ *
        ∑ σ, ip C (rotate (shuffle W σ) B) := by
  have he : ip (merge W a a * C) (push (appendEquiv W a a) * B) =
      ip C ((push (appendEquiv W a a))ᵀ * (merge W a a * B)) := by
    rw [merge,ip_adjoint,transpose_mul,symm_tr]
    simp only [Matrix.mul_assoc]
  rw [he]
  have hr (i : (Fin a → W) × (Fin a → W)) (j : Y) :
      ((push (appendEquiv W a a))ᵀ * (merge W a a * B)) i j =
        (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ * ∑ σ, B (shuffle W σ i) j := by
    rw [tr_push_apply]
    exact merge_apply (B.col j) i
  simp only [ip_sum,hr,rotate_apply]
  rw [Finset.mul_sum]
  conv_rhs => rw [show ∑ σ, _ =
    ∑ i, ∑ j, (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ *
      (∑ σ, C i j * B (shuffle W σ i) j) by
        simp only [Finset.mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_sum,mul_left_comm]

end LogRank.TangentAlgebra

