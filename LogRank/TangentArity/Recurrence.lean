module
public import LogRank.TangentArity.Geometric

/-!
# Telescoping the strip estimates

Here E(t) = t log d − H_t is the entropy deficit at order t.
The argument only uses nonnegativity, a bad initial increment, and the
upper and lower estimates on increments.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real

def level (M : ℕ) (E : ℕ → ℝ) (i : ℕ) : ℝ :=
  E (M^i) / ((M^i : ℕ)*log M) - i

def charge (M i k : ℕ) : ℝ := (1+slope k/1000)*i*log M

def Step (E : ℕ → ℝ) (n m : ℕ) (c : ℝ) : Prop :=
  (2*(E (m+1)-E m)-c)*n ≤ E ((m+1)*n)-E (m*n)-E n

variable {M i j k n L : ℕ} {E : ℕ → ℝ} {c : ℝ}

lemma sum_steps (h₀ : E 0 = 0)
    (h : ∀ m : ℕ, m < L → Step E n m c) :
    (2*E L-L*c)*n ≤ E (L*n)-L*E n := by
  induction L with
  | zero => simp [h₀]
  | succ L ih =>
    have h₁ := h L (by omega)
    unfold Step at h₁
    rw [Nat.cast_succ]
    linarith only [ih (fun m hm => h m (by omega)),h₁]

lemma level_step (hM : 1 < M) (h₀ : E 0 = 0)
    (h : ∀ m : ℕ, m < M^i → Step E (M^(j*i)) m (charge M i k)) :
    level M E ((j+1)*i) ≥ level M E (j*i) + 2*level M E i - slope k*i/1000 := by
  have hm : 1 < (M:ℝ) := by exact_mod_cast hM
  have ht : 0 < log (M:ℝ) := log_pos hm
  have hu := sum_steps h₀ h
  unfold charge at hu
  unfold level
  rw [Nat.succ_mul, Nat.add_comm (j*i) i, pow_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
  apply le_of_sub_nonneg
  field_simp
  linarith only [hu]

lemma init_sum (hE : 0 ≤ E n) (h : ∀ t : ℕ, n ≤ t → c ≤ E (t+1) - E t)
    (hL : n ≤ L) :
    ((L:ℝ)-n)*c ≤ E L := by
  induction L, hL using Nat.le_induction with
  | base => simpa
  | succ L hL ih =>
    rw [Nat.cast_succ]
    linarith only [ih,h L hL]

lemma init_level (hn : 1 < n) (hl : 1000 ≤ log (n:ℝ)) (hE : 0 ≤ E n)
    (h : ∀ t : ℕ, n ≤ t → 1.3*log (n:ℝ) ≤ E (t+1) - E t) :
    1/32 ≤ level (100*n) E 1 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have h₁ := init_sum hE h (L := 100*n) (by omega)
  have h₂ : (1:ℝ) < ((100*n : ℕ) : ℝ) := by exact_mod_cast (show 1 < 100*n by omega)
  have h₃ : 0 < log ((100*n : ℕ) : ℝ) := log_pos h₂
  unfold level
  rw [pow_one, Nat.cast_one, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  push_cast at h₁ ⊢
  rw [log_mul (by norm_num) (by positivity)]
  have h₄ := log_le_sub_one_of_pos (show 0 < (100:ℝ) by norm_num)
  linarith only [hn',h₁,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]


lemma slope_bound {R : ℝ} (hM : 1 < M) (hi : 1 ≤ i)
    (h₀ : E 0 = 0) (h : ∀ t : ℕ, t < M^i → E (t+1) - E t ≤ R*log ((M^i:ℕ):ℝ)) :
    level M E i < R*i := by
  have hE : E (M^i) ≤ ((M^i : ℕ) : ℝ) * (R * log ((M^i : ℕ) : ℝ)) := by
    suffices ∀ t : ℕ, t ≤ M^i → E t ≤ (t:ℝ)*(R*log ((M^i:ℕ):ℝ)) from this _ le_rfl
    intro t
    induction t with
    | zero => simp [h₀]
    | succ t ih =>
      intro ht
      rw [Nat.cast_succ]
      linarith only [ih (by omega),h t ht]
  have hm : 1 < (M:ℝ) := by exact_mod_cast hM
  have ht : 0 < log (M:ℝ) := log_pos hm
  have h₁ : 0 < (i:ℝ) := by exact_mod_cast hi
  rw [Nat.cast_pow, log_pow] at hE
  rw [level,Nat.cast_pow,sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
  linarith only [hE,mul_pos (mul_pos (pow_pos (zero_lt_one.trans hm) i) ht) h₁]

/-- A bad initial increment forces failure of one of the strip estimates
or a large increment before the final order. -/
theorem failed_step {A N : ℕ} {R : ℝ}
    (hn : 1 < n) (hl : 1000 ≤ log (n:ℝ)) (h₀ : E 0 = 0) (hE : ∀ t, 0 ≤ E t)
    (h : ∀ t : ℕ, n ≤ t → 1.3*log (n:ℝ) ≤ E (t+1) - E t)
    (hR : 32*R ≤ slope N)
    (hu : ∀ t : ℕ, t < (100*n)^(jump A ^ N) →
      E (t+1) - E t ≤ R*log (((100*n)^(jump A ^ N) : ℕ):ℝ)) :
    ∃ k : ℕ, k < N ∧ ∃ j : ℕ, A ≤ j ∧ j < jump A ∧
      ∃ m : ℕ, m < (100*n)^(jump A ^ k) ∧
        ¬Step E ((100*n)^(j*jump A ^ k)) m (charge (100*n) (jump A ^ k) k) := by
  let M := 100*n
  have hM : 1 < M := by unfold M; omega
  have h₁ := init_level hn hl (hE n) h
  have h₂ : ∀ i : ℕ, i ≤ jump A ^ N → -(i:ℝ) ≤ level M E i := by
    intro i _
    have ht := log_pos (show 1 < (M:ℝ) by exact_mod_cast hM)
    rw [level,le_sub_iff_add_le,neg_add_cancel]
    exact div_nonneg (hE _) (by positivity)
  by_contra! hfail
  have h₃ : slope N * (jump A ^ N : ℕ) / 32 ≤ level M E (jump A ^ N) := by
    apply geometric h₁ h₂
    intro k hk j hj hj'
    exact level_step hM h₀ (hfail k hk j hj hj')
  have h₄ := slope_bound hM (i := jump A ^ N) (Nat.one_le_pow _ _ (jump_pos _)) h₀ hu
  change level M E (jump A ^ N) < R * (jump A ^ N : ℕ) at h₄
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) (jump A ^ N))]

end LogRank.TangentArity

