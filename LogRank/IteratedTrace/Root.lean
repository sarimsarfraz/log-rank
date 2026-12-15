module
public import LogRank.IteratedTrace.Balance
public import LogRank.SongZhang

/-! A common optimization lemma for dyadic protocols. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}


open Real

/-- One common price covers every matrix in the residual rank range. -/
def Cubic (C : ℝ) : Prop :=
  ∀ d r : ℕ, 1 ≤ d → r ≤ d → ∀ z : ℝ, 0 < z →
    (r:ℝ)*log (2*d)^21 ≤ z^3 → UpTo r ⌊C*z⌋₊

theorem cubic : ∃ C : ℝ, 1 ≤ C ∧ Cubic C := by
  obtain ⟨C,hC,hc⟩ := SongZhang.cube_root_total
  refine ⟨C,hC,?_⟩
  intro d r hd hr z hz he X Y _ _ M hM
  obtain ⟨n,hp,hn⟩ := hc sign sign_injective M
  change (n:ℝ) ≤ C*(rank M:ℝ)^(1/3:ℝ)*log (2*(rank M:ℝ))^7 at hn
  apply hp.mono
  apply Nat.le_floor
  apply hn.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  by_cases hm : rank M = 0
  · simpa [hm] using hz.le
  have hm' : 1 ≤ rank M := by omega
  have hl : 0 ≤ log (2*(rank M:ℝ)) := (log_pos' hm').le
  have hl' := log_le_log (by positivity : 0 < 2*(rank M:ℝ))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hM.trans hr)) (by norm_num))
  apply (pow_le_pow_iff_left₀ (by positivity) hz.le (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow,one_div,show (3:ℝ) = ↑(3:ℕ) by norm_num,
    rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide),← pow_mul]
  apply le_trans _ he
  change (rank M:ℝ)*log (2*(rank M:ℝ))^21 ≤ _
  exact mul_le_mul (Nat.cast_le.mpr hM) (pow_le_pow_left₀ hl hl' _) (by positivity)
    (Nat.cast_nonneg _)

/-- A protocol at every dyadic choice of the rank parameter. Its
overhead can vary with the problem but must be linear in that choice. -/
def Family (M : X → Y → Bool) (d h : ℕ) (A : ℝ) :=
  ∀ a c : ℕ, UpTo (d/(2^a)^h) c →
    ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤ c + 96*A*2^a

theorem optimize {M : X → Y → Bool} [Fintype X] [Fintype Y]
    {C A : ℝ} (hc : Cubic C) (hC : 1 ≤ C) (hd : 1 ≤ d) (ha : 0 < A)
    (hr : rank M ≤ d) (hf : Family M d h A) :
    ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤ (C+192)*bound d h A := by
  have hz := bound_pos hd ha h
  have h₀ : 0 ≤ C*bound d h A := mul_nonneg (by linarith) hz.le
  have ht := Nat.floor_le h₀
  by_cases hl : bound d h A ≤ A
  · have hh : UpTo d ⌊C*bound d h A⌋₊ := hc d d hd le_rfl _ hz (low_balance hd ha hl)
    exact ⟨_,hh M hr,ht.trans (mul_le_mul_of_nonneg_right (by linarith) hz.le)⟩
  obtain ⟨a,h₁,h₂⟩ := round ((one_lt_div ha).mpr (lt_of_not_ge hl))
  have hh : UpTo (d/(2^a)^h) ⌊C*bound d h A⌋₊ := hc d _ hd (Nat.div_le_self _ _) _ hz (high_balance hd ha h₁)
  obtain ⟨n,hp,hb⟩ := hf a _ hh
  refine ⟨n,hp,hb.trans ?_⟩
  have he : (2:ℝ)^a*A ≤ 2*bound d h A := (le_div_iff₀ ha).mp (by rwa [mul_div_assoc])
  linarith only [ht,he]

end LogRank.IteratedTrace
