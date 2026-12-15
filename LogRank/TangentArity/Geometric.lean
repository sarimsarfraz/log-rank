module
public import LogRank.TangentStates.Comparison

/-!
# Geometric scales for the doubled entropy inequality

A single increment at scale i can be repeated above A i. Using the
last 999 thousandths of the next interval gives a gain of 3/2 per scale.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real

def jump (A : ℕ) : ℕ := 1000*(A+1)
def slope (k : ℕ) : ℝ := (3/2:ℝ)^k

lemma slope_one (k : ℕ) : 1 ≤ slope k := one_le_pow₀ (by norm_num)

lemma jump_pos (A : ℕ) : 1 ≤ jump A := by unfold jump; omega

variable {a : ℕ → ℝ} {A i k : ℕ}

lemma advance_many
    (h : ∀ j : ℕ, A ≤ j → j < jump A →
      a ((j+1)*i) ≥ a (j*i) + 2*a i - slope k*i/1000)
    (hi : slope k*i/32 ≤ a i) (t : ℕ) (ht : A+t ≤ jump A) :
    a (A*i) + t*(slope k*i/17) ≤ a ((A+t)*i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : 0 ≤ slope k * i := mul_nonneg (zero_le_one.trans (slope_one _)) (by positivity)
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [hs,hi,ih (by omega),h (A+t) (by omega) (by omega)]

theorem geometric {N : ℕ}
    (h₁ : 1/32 ≤ a 1)
    (h₀ : ∀ i : ℕ, i ≤ jump A ^ N → -(i:ℝ) ≤ a i)
    (h : ∀ k : ℕ, k < N → ∀ j : ℕ, A ≤ j → j < jump A →
      let i := jump A ^ k
      a ((j+1)*i) ≥ a (j*i) + 2*a i - slope k*i/1000) :
    slope N*(jump A ^ N : ℕ)/32 ≤ a (jump A ^ N) := by
  induction N with
  | zero => simpa [slope] using h₁
  | succ n ih =>
    let i := jump A ^ n
    have hi : 1 ≤ i := Nat.one_le_pow _ _ (jump_pos _)
    have hj : i ≤ jump A ^ (n+1) := Nat.pow_le_pow_right (jump_pos A) (by omega)
    have hk : A + (jump A - A) = jump A := by unfold jump; omega
    have hh := ih (fun i h' => h₀ i (h'.trans hj)) (fun k h' => h k (by omega))
    have hm := advance_many (A := A) (i := i) (k := n) (h n (by omega)) hh (jump A-A) hk.le
    rw [hk, Nat.cast_sub (show A ≤ jump A by unfold jump; omega)] at hm
    have hv := h₀ (A*i) (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by unfold jump; omega))
    have hw : (1:ℝ) ≤ slope n * i := one_le_mul_of_one_le_of_one_le (slope_one _)
      (by exact_mod_cast hi)
    have hs : (A:ℝ)*i ≤ A*slope n*i := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (slope_one _))
        (by positivity)
    have hx : 0 ≤ (A:ℝ) * slope n * i := by
      have hs := slope_one n
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (zero_le_one.trans hw)]
    rw [pow_succ']
    change slope (n+1)*((jump A*i:ℕ):ℝ)/32 ≤ a (jump A*i)
    rw [show slope (n+1) = slope n * (3/2) by rw [slope,slope,pow_succ],Nat.cast_mul]
    have he : (jump A:ℝ) = 1000*(A+1:ℝ) := by simp [jump]
    rw [he] at hm ⊢
    rw [Nat.cast_mul] at hv
    linarith only [hw,hx,hv,hm,hs]

end LogRank.TangentArity
