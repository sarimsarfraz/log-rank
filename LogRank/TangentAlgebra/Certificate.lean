module

public import LogRank.TangentAlgebra.Select
public import LogRank.TangentAlgebra.Cost
public import LogRank.TangentAlgebra.Tensor

/-!
# Normalization and operator bounds for the selected witness
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel
variable {A W V I J : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype V]
  [Fintype I] [Fintype J] {M : ℝ} {n a : ℕ}

lemma factorial_base (a : ℕ) (M : ℝ) : (a.factorial:ℝ) ≤ base a M := by
  unfold base
  exact_mod_cast (show a.factorial ≤ 2 ^ TangentAlgebra.scale a M from calc
    _ ≤ a^a := Nat.factorial_le_pow a
    _ ≤ (2^a)^a := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a)).le a
    _ = 2^(a*a) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
      (le_trans (by nlinarith : a*a ≤ (a+1)^2) (scale_lower _ _)))

lemma budget_base (a : ℕ) (M : ℝ) : budget a ≤ base a M ^ 3 := by
  have hh := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ a)).trans
    (base_pow a M)
  rw [budget,pow_succ' _ 2]
  exact mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_base _ _) _)
    (sq_nonneg _) (by unfold base; positivity)

def size (a : ℕ) (M : ℝ) : ℝ := base a M ^ (a+1)

lemma size_base (a : ℕ) (M : ℝ) : base a M ≤ size a M :=
  le_self_pow₀ (base_one _ _) (Nat.succ_ne_zero _)

lemma size_one (a : ℕ) (M : ℝ) : 1 ≤ size a M := (base_one _ _).trans (size_base _ _)

lemma size_positive (a : ℕ) (M : ℝ) : 0 < size a M :=
  zero_lt_one.trans_le (size_one _ _)

lemma base_large (ha : 1 ≤ a) (M : ℝ) : 16 ≤ base a M := by
  rw [base,show (16:ℝ) = 2^4 by norm_num]
  exact pow_le_pow_right₀ (by norm_num)
    ((show 4 ≤ (a+1)^2 by nlinarith).trans (scale_lower _ _))

lemma size_large (ha : 1 ≤ a) (M : ℝ) : 16 ≤ size a M :=
  (base_large ha M).trans (size_base _ _)

lemma penalty_eq (a : ℕ) (M : ℝ) :
    penalty (TangentAlgebra.scale a M) = (base a M ^ 14)⁻¹ := by
  rw [penalty,base,← pow_mul,mul_comm]

lemma portion_inv (n : ℕ) : (portion n)⁻¹ = 1 + ((2:ℝ)^n)^2 := by
  rw [portion,inv_inv,← pow_mul,mul_comm]

lemma limit_bound (a : ℕ) (M : ℝ) :
    4 * limit (TangentAlgebra.scale a M) a ≤ (size a M ^ 20)^2 := by
  have hb := base_two a M
  have hx := base_one a M
  have hn : 0 < base a M := by linarith
  have hf : 1 ≤ (a.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos a
  have ht : ((a.factorial:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hf)
  rw [limit,mul_inv,portion_inv,blockWeight,mul_pow,mul_inv,penalty_eq,inv_pow,
    inv_pow,inv_inv,← base]
  calc
    _ ≤ base a M ^ 2 * ((base a M ^ 3) *
        (1 * ((base a M ^ 14)^(a-1))^2)) := by
      refine mul_le_mul (by nlinarith) (mul_le_mul ?_ (mul_le_mul_of_nonneg_right ht
        (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
      have hx' := one_le_pow₀ (n := 2) hx
      nlinarith only [hx',mul_le_mul_of_nonneg_right hb (sq_nonneg (base a M))]
    _ ≤ _ := by
      rw [one_mul,size]
      simp only [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ hx (by omega)

lemma energy_nuclear [DecidableEq I] {R : Mat I} (hr : R.PosSemidef)
    {G : Matrix I J ℝ} (hn : ip (G*Gᵀ) R = 1) (z : ℝ) :
    nuclear (z • (R*G))^2 ≤ z^2 * R.trace := by
  have hg : hs2 (root hr * G) = 1 := by
    rw [hs2_tr,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (root hr)ᵀ,root_gram]
    rw [ip_cogram,ip] at hn
    exact hn
  rw [ScaleNuclear.scale,mul_pow,sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h := schatten_sq (root hr) (root hr * G)ᵀ
  rwa [transpose_transpose,hs2_transpose,hg,mul_one,hs2_tr,root_gram,← Matrix.mul_assoc,
    root_mul] at h

variable [DecidableEq W] {D : Family A W} {G F : Matrix (A → W) V ℝ}

structure Certificate (n : ℕ) (D : Family A W) (G : Matrix (A → W) V ℝ) : Prop where
  profile : Profile D
  sym : SymmetricRows G
  normal : ip (G*Gᵀ) (whole n D) = 1
  control : Controlled n D (G*Gᵀ)

lemma Controlled.full {Z : Mat (A → W)} (hz : Z.PosSemidef) (h : Controlled n D Z) :
    Dom Z ((4 * limit n (Fintype.card A)) • 1) := by
  intro v
  have ht := ip_dom (pull_psd (allWords A W).symm (posSemidef_projector v)) (h univ)
  rw [ip_comm,effect_pair,← ip_pull (cutWords W univ),pull_cancel',all_extension] at ht
  rw [card_univ,← ip_pull (allWords A W),pull_cancel',pull_smul,pull_one,ip,
    symm_of_psd hz,← quad_trace,ip_comm,ip,
    symm_of_psd (PosSemidef.one.smul (show 0 ≤ 4 * limit n (Fintype.card A) from
      mul_nonneg (by norm_num) (limit_pos _ _).le)),← quad_trace] at ht
  exact ht

lemma Certificate.operator (h : Certificate (TangentAlgebra.scale a M) D G)
    (ha : Fintype.card A = a) : Op G (size a M ^ 20) := by
  have he := h.control.full (cogram_psd G)
  rw [ha] at he
  suffices ht : Op Gᵀ (size a M ^ 20) by simpa only [transpose_transpose] using ht.transpose
  have hb := pow_nonneg (size_positive a M).le 20
  refine ⟨hb, fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg hb (vnorm_nn _)),← quad_gram,transpose_transpose,mul_pow,vnorm_sq]
  apply (he v).trans
  rw [quad,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (limit_bound _ _) (dot_nn _)

theorem certificate [DecidableEq V] [Nonempty (A → W)] (ha : Fintype.card A ≤ n)
    (hs : SymmetricRows F) (hf : F ≠ 0) :
    ∃ (D : Family A W) (G : Matrix (A → W) V ℝ) (z : ℝ),
      Certificate n D G ∧ 0 < z ∧ F = z • (whole n D * G) ∧
      nuclear F ^ 2 ≤ z^2 * budget (Fintype.card A) := by
  obtain ⟨X,hX⟩ := select ha hs hf
  let D := weights n X
  let G := normalized n F X
  let z := ScaleAlgebra.scale (whole n D) 1 F
  have hd : Profile D := weights_profile ha X
  have hp := whole_pd n hd.adm
  have hn : ip (G*Gᵀ) (whole n D) = 1 := by
    rw [ip_cogram]
    have he := witness_norm hp PosDef.one hf
    rwa [energy,act,transpose_one,Matrix.mul_one] at he
  have he : F = z • (whole n D * G) := by
    have he := witness_recover hp PosDef.one hf
    rwa [act,transpose_one,Matrix.mul_one] at he
  refine ⟨D,G,z,⟨hd,hs.witness ((trial_invariant _ _ _).marginals.whole_invariant _),
    hn,hX⟩,scale_pos hp PosDef.one hf,he,?_⟩
  rw [he]
  exact (energy_nuclear hp.posSemidef hn z).trans
    (mul_le_mul_of_nonneg_left (hd.whole_trace n) (sq_nonneg _))

end LogRank.TangentAlgebra

