module

public import LogRank.ScaleTransfer.Spec
public import LogRank.CubePower.Blocks

/-!
# Information cost of unequal powers

At a geometric progression of scales with ratio 2a, compare the joint
preparation with two independent preparations, one for each register.
The cost per copy of the smaller register depends only logarithmically on a.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U]
  [DecidableEq V] [DecidableEq U] {μ : Law X}

namespace Comparison

variable (s : Signal μ V) (t : Signal μ U)

def joint (n : ℕ) := s.S t n n

def info (a n : ℕ) := (s.copies (a*n)).II (t.copies n)

lemma joint_nn (n : ℕ) : 0 ≤ joint s t n := s.S_nonneg _ _ _

lemma joint_le (n : ℕ) :
    joint s t n ≤ n * log ((Fintype.card V : ℝ) * Fintype.card U) := by
  have hh := s.S_mult t 1 1 n
  rw [mul_one] at hh
  have hd := (s.blocks t 1 1).H_le
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_one, Nat.cast_mul] at hd
  exact hh.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))

lemma conditional (m n a : ℕ) : joint s t (m+a*n) - joint s t m ≤
    a * (joint s t (m+n) - joint s t m) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := s.S_more t m m n n (a*n) (a*n)
    rw [add_comm (a*n) m] at h
    unfold joint at *
    rw [Nat.succ_mul, ← add_assoc, Nat.cast_succ]
    linarith

lemma compare (a n : ℕ) :
    info s t a n ≤ joint s t (a*n) + joint s t n - joint s t (a*n+n) := by
  let m := a*n
  have h₁ := s.S_more t m 0 0 n 0 m
  have h₂ := s.S_more t 0 n m m n 0
  simp only [zero_add, add_zero, add_comm n m] at h₁ h₂
  have hi : info s t a n = s.S t m 0 + s.S t 0 n - s.S t m n := by
    rw [s.S_left, s.S_right]
    rfl
  rw [hi]
  change _ ≤ s.S t m m + s.S t n n - s.S t (m+n) (m+n)
  linarith

lemma step (a n : ℕ) :
    joint s t (2*a*n) ≤ 2*a * joint s t n - a * info s t a n := by
  have h₁ := conditional s t (a*n) n a
  have h₂ := mul_le_mul_of_nonneg_left (compare s t a n) (Nat.cast_nonneg (α := ℝ) a)
  have h₃ : joint s t (a*n) ≤ a * joint s t n := s.S_mult t n n a
  rw [mul_assoc, two_mul (a*n)]
  linarith only [h₁,h₂,h₃]

lemma telescope {a n J : ℕ} {A D : ℝ}
    (hD : log ((Fintype.card V : ℝ) * Fintype.card U) ≤ D)
    (hbad : ∀ j < J, A * ((2*a)^j*n : ℕ) ≤ info s t a ((2*a)^j*n)) :
    joint s t ((2*a)^J*n) ≤ ((2*a)^J*n : ℕ) * (D-J*A/2) := by
  induction J with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_div,sub_zero]
    exact (joint_le s t n).trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
  | succ J ih =>
    rw [pow_succ', mul_assoc]
    refine (step s t _ _).trans ?_
    have hu := mul_le_mul_of_nonneg_left (ih fun j hj => hbad j (by omega))
      (by positivity : (0:ℝ) ≤ 2*a)
    have hv := mul_le_mul_of_nonneg_left (hbad J (by omega)) (Nat.cast_nonneg (α := ℝ) a)
    push_cast at hu hv ⊢
    linarith only [hu,hv]

/-- One good scale, starting at any specified integer n. -/
theorem exists_index {a n : ℕ} {A D : ℝ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hA : 0 < A)
    (hD : log ((Fintype.card V : ℝ) * Fintype.card U) ≤ D) :
    ∃ j : ℕ, (j:ℝ) ≤ 2*D/A ∧ info s t a ((2*a)^j*n) ≤ A*((2*a)^j*n : ℕ) := by
  have hd : 0 ≤ D := by
    have hh := (joint_nn s t 1).trans (joint_le s t 1)
    simpa using hh.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg 1))
  let J := ⌊2*D/A⌋₊ + 1
  by_contra! hb
  have hh : 0 ≤ ((2*a)^J*n : ℕ) * (D-J*A/2) := by
    refine (joint_nn s t _).trans (telescope s t hD ?_)
    intro j hj
    have hu : (j:ℝ) ≤ 2*D/A := le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj))
      (Nat.floor_le (by positivity))
    exact (hb j hu).le
  have hk : 0 < (↑((2*a)^J*n : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hi := nonneg_of_mul_nonneg_right hh hk
  have hu : 2*D/A < J := by simpa [J] using Nat.lt_floor_add_one (2*D/A)
  linarith [(div_lt_iff₀ hA).mp hu]



lemma index_bound {a n j : ℕ} (ha : 1 ≤ a) :
    n ≤ (2*a)^j*n ∧
      (↑((2*a)^j*n : ℕ) : ℝ) = (n:ℝ) * exp (j * log (2*a:ℝ)) := by
  have h : 0 < (2*a:ℝ) := by positivity
  refine ⟨Nat.le_mul_of_pos_left n (by positivity),?_⟩
  rw [← log_pow, exp_log (by positivity)]
  push_cast
  ring

def rate (D f : ℝ) (a : ℕ) := 6400 * (D+1) * log (2*a:ℝ) / f

lemma rate_pos {D f : ℝ} {a : ℕ} (hD : 1 ≤ D) (hf : 0 < f) (ha : 1 ≤ a) :
    0 < rate D f a := by
  have h : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hl := log_pos (show 1 < (2*a:ℝ) by linarith)
  unfold rate
  positivity

/-- The entropy budget for the two unequal degrees (am,m). -/
theorem block {K D f : ℝ} {a n : ℕ}
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hf : 0 < f) (ha : 1 ≤ a)
    (hdim : (Fintype.card V : ℝ) * Fintype.card U ≤ K^(100*(D+1)))
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ 2*K^(f/32)) :
    ∃ j : ℕ, let m := (2*a)^j*n
             n ≤ m ∧ (m:ℝ) ≤ 2*K^(f/16) ∧ info s t a m ≤ rate D f a * m := by
  have hk : 0 < K := by linarith
  have hp : 0 < (Fintype.card V : ℝ) * Fintype.card U := by
    have hv := s.ensemble.state.rank_pos.trans_le (rank_le_card_width _)
    have hu := t.ensemble.state.rank_pos.trans_le (rank_le_card_width _)
    positivity
  have hl := log_le_log hp hdim
  rw [log_rpow hk] at hl
  obtain ⟨j,hj,hi⟩ := exists_index s t ha hn (rate_pos hD hf ha) hl
  obtain ⟨hm,he⟩ := index_bound (j := j) (n := n) ha
  refine ⟨j,hm,?_,hi⟩
  have hc : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hla := log_pos (show 1 < (2*a:ℝ) by linarith)
  have hq : (j:ℝ) * log (2*a:ℝ) ≤ log K * (f/32) := by
    have hj' := (le_div_iff₀ (rate_pos hD hf ha)).mp hj
    unfold rate at hj'
    have hd' : 0 < D+1 := by linarith
    field_simp at hj'
    linarith only [hj']
  rw [he, show f/16 = f/32 + f/32 by ring, rpow_add hk, ← mul_assoc]
  exact mul_le_mul hn' (by rw [rpow_def_of_pos hk]; exact exp_le_exp.mpr hq)
    (exp_pos _).le (by positivity)

theorem power_two_block {K D f : ℝ} (u : ℕ)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hf : 0 < f)
    (hdim : (Fintype.card V : ℝ) * Fintype.card U ≤ K^(100*(D+1))) :
    ∃ j : ℕ, let m : ℕ := 2^j
             K^(f/32) ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*K^(f/16) ∧
             info s t (2^u) m ≤ (10^6 * (2+u:ℝ) * (D+1) / f) * m := by
  have hk : 0 < K := by linarith
  have hlk := log_nonneg (by linarith : 1 ≤ K)
  have hl2 := log_pos (by norm_num : (1:ℝ)<2)
  let q := ⌈log K * (f/32) / log 2⌉₊
  have hq : log K * (f/32) ≤ q * log 2 := (div_le_iff₀ hl2).mp (Nat.le_ceil _)
  have hq' : (q:ℝ) * log 2 ≤ log 2 + log K * (f/32) := by
    have ht : (q:ℝ) < log K * (f/32) / log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ hl2).mp (show (q:ℝ)-1 < _ by
      exact sub_lt_iff_lt_add.mpr ht)]
  have hn : K^(f/32) ≤ (↑(2^q : ℕ) : ℝ) := by
    push_cast
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow,log_rpow hk,mul_comm]
    exact hq
  have hn' : (↑(2^q : ℕ) : ℝ) ≤ 2*K^(f/32) := by
    push_cast
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
      log_mul (by norm_num) (by positivity), log_rpow hk,mul_comm (f/32)]
    exact hq'
  obtain ⟨j,hj,hj',hi⟩ := block s t hK hD hf (show 1 ≤ (2^u:ℕ) from Nat.one_le_pow _ _ (by norm_num))
    hdim (show 1 ≤ (2^q:ℕ) from Nat.one_le_pow _ _ (by norm_num)) hn'
  refine ⟨(u+1)*j+q,?_⟩
  dsimp only
  rw [pow_add,pow_mul,pow_succ' 2 u]
  refine ⟨hn.trans (Nat.cast_le.mpr hj),hj',hi.trans (mul_le_mul_of_nonneg_right ?_
    (Nat.cast_nonneg _))⟩
  unfold rate
  refine div_le_div_of_nonneg_right ?_ hf.le
  rw [mul_right_comm 6400]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤ D+1)
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow]
  have hl : log 2 ≤ 2 := log_le_self (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) u]

end Comparison
end LogRank.ScaleTransfer
