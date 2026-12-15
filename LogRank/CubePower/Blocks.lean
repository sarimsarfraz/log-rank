module
public import LogRank.CubePower.Registers

/-! Subadditivity at two register counts and the entropy potential. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


namespace Signal
variable (a : Signal μ ι) (b : Signal μ κ)

lemma S_left (m : ℕ) : a.S b m 0 = (a.copies m).H := by
  apply H_pull _ _ (Equiv.prodUnique _ _)
  intro x i
  change (a.copies m).v x i.1 * (∏ j : Fin 0, b.v x (i.2 j)) = (a.copies m).v x i.1
  simp

lemma S_right (n : ℕ) : a.S b 0 n = (b.copies n).H := by
  apply H_pull _ _ (Equiv.uniqueProd _ _)
  intro x i
  change (∏ j : Fin 0, a.v x (i.1 j)) * (b.copies n).v x i.2 = (b.copies n).v x i.2
  simp

lemma S_zero : a.S b 0 0 = 0 := by rw [S_left]; exact a.ensemble.H_zero

lemma S_nonneg (m n : ℕ) : 0 ≤ a.S b m n := (a.blocks b m n).H_nonneg

lemma S_mult (m n t : ℕ) : a.S b (t*m) (t*n) ≤ (t:ℝ) * a.S b m n := by
  induction t with
  | zero => simp [S_zero]
  | succ t ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (a.S_mono b _ _ _ _).trans (add_le_add_left ih _)

lemma S_cond (m n t : ℕ) :
    a.S b (t*m) n - a.S b 0 n ≤ (t:ℝ) * (a.S b m n - a.S b 0 n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht := a.S_more b 0 n m 0 (t*m) 0
    simp only [zero_add,add_zero] at ht
    rw [Nat.succ_mul,Nat.cast_succ]
    linarith

lemma S_compare (m n : ℕ) :
    a.S b m 0 + a.S b 0 n - a.S b m n ≤ 2*a.S b m n - a.S b (2*m) (2*n) := by
  have h := a.S_more b m 0 0 n 0 n
  have h' := a.S_more b 0 n m n m 0
  simp only [zero_add,add_zero] at h h'
  rw [two_mul m,two_mul n]
  linarith

def gain (n : ℕ) := (a.copies n).II (b.copies n)

lemma gain_eq (n : ℕ) : a.gain b n = a.S b n 0 + a.S b 0 n - a.S b n n := by
  rw [S_left,S_right]
  rfl

def potential (d n : ℕ) := (d:ℝ) * a.S b n 0 + 2 * a.S b (d*n) n

lemma potential_nonneg (d n : ℕ) : 0 ≤ a.potential b d n :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (a.S_nonneg b n 0))
    (mul_nonneg (by norm_num) (a.S_nonneg b _ _))

lemma potential_first {d : ℕ} (hcard : Fintype.card κ ≤ Fintype.card ι ^ d) :
    a.potential b d 1 ≤ 5 * d * log (Fintype.card ι:ℝ) := by
  have hn (α : Type) [Fintype α] (u : Signal μ α) : 0 < (Fintype.card α:ℝ) :=
    Nat.cast_pos.mpr (u.ensemble.state.rank_pos.trans_le (rank_le_card_width _))
  have hb := b.H_le.trans (log_le_log (hn κ b)
    (by exact_mod_cast hcard : (Fintype.card κ:ℝ) ≤ (Fintype.card ι:ℝ)^d))
  rw [log_pow] at hb
  have hs := a.S_mono b d 0 0 1
  have hm := a.S_mult b 1 0 d
  simp only [zero_add,add_zero,mul_zero,mul_one] at hs hm
  have h₁ : a.S b 1 0 = a.H := by rw [S_left]; exact a.ensemble.H_one
  have h₂ : a.S b 0 1 = b.H := by rw [S_right]; exact b.ensemble.H_one
  rw [potential,mul_one]
  rw [h₂] at hs
  have ht := mul_le_mul_of_nonneg_left (h₁.le.trans a.H_le) (Nat.cast_nonneg (α := ℝ) d)
  linarith

lemma potential_step (d n : ℕ) :
    a.potential b d (2*d*n) ≤ 2*(d:ℝ) * (a.potential b d n - d*a.gain b n) := by
  have hu := a.S_mult b (d*n) 0 2
  have hv := a.S_mult b (2*(d*n)) (2*n) d
  simp only [Nat.cast_ofNat,mul_zero,← Nat.mul_assoc] at hu hv
  rw [show d*2*n = 2*d*n by ring,show d*2*d*n = d*(2*d*n) by ring] at hv
  have h := a.S_compare b (d*n) n
  rw [← Nat.mul_assoc] at h
  rw [potential,potential,gain_eq]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d),hv,
    mul_le_mul_of_nonneg_left (a.S_cond b n n d) (Nat.cast_nonneg (α := ℝ) d)]

end Signal
end LogRank.CubePower
