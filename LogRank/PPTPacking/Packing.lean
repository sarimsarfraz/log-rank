module
public import LogRank.PPTPacking.Cover
public import LogRank.PPTComplete

/-!
# A packing bound for PPT interpolation of real rank-one projectors
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X : Type} [Fintype I] [Fintype X] {u : X → I → ℝ} {γ A : ℝ}

lemma depth (h : 1 ≤ A) :
    ∃ n : ℕ, 1 < 4^n * (1/A^2) ∧ (n:ℝ) ≤ log (2*A) / log 2 := by
  have ha : 0 < A := zero_lt_one.trans_le h
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  let x := log A / log 2
  let n := ⌊x⌋₊ + 1
  have hlt : x < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one x
  have hn : A < 2^n := by
    rw [← log_lt_log_iff ha (by positivity),log_pow]
    exact (div_lt_iff₀ hp).mp hlt
  refine ⟨n,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),one_mul,
      show (4:ℝ) = 2^2 by norm_num,pow_right_comm]
    exact pow_lt_pow_left₀ hn ha.le (by decide)
  · have hf := Nat.floor_le (div_nonneg (log_nonneg h) hp.le)
    rw [log_mul (by norm_num) ha.ne',add_div,div_self hp.ne']
    dsimp only [n,x]
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add_right hf _

/-- Natural logarithm of the packing number at projector separation 1/A. -/
def bound (r : ℕ) (A γ : ℝ) :=
  2^26 * log (2*A) * log (2*(r:ℝ))^2 / (log 2 * γ^2)

lemma bound_nonneg (r : ℕ) (h : 1 ≤ A) (γ : ℝ) : 0 ≤ bound r A γ := by
  have hA := log_nonneg (show 1 ≤ 2*A by linarith)
  have h₂ := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold bound
  positivity

/-- The test may vary with each separated set inside the packing argument. -/
theorem packing (hγ : 0 < γ) (hu : ∀ x, UnitVec (u x)) (hs : LocalSecants u γ)
    (hA : 1 ≤ A) (hd : ∀ x y, x ≠ y → 1/A^2 ≤ gap (u x) (u y)) :
    log (Fintype.card X) ≤ bound (Fintype.card I) A γ := by
  by_cases hn : Fintype.card X = 0
  · rw [hn,Nat.cast_zero,log_zero]
    exact bound_nonneg _ hA _
  obtain ⟨n,hn',hl⟩ := depth hA
  have he := covering product_bound hγ hu hs hd n univ (R:=1) one_pos
    (by simpa using fun x y => gap_upper (u x) (u y))
    (by simpa using hn')
  rw [card_univ] at he
  have h := log_le_log (by positivity) he
  rw [log_exp] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hl (localCost_nn I γ)).trans_eq
    (by unfold localCost bound; ring))

/-- A single test interpolating all the squared overlaps suffices. -/
theorem packing_of_interpolation (hγ : 0 < γ) (hu : ∀ x, UnitVec (u x))
    (hs : Interpolates u γ) (hA : 1 ≤ A)
    (hd : ∀ x y, x ≠ y → 1/A^2 ≤ gap (u x) (u y)) :
    log (Fintype.card X) ≤ bound (Fintype.card I) A γ :=
  packing hγ hu (hs.secants hu).local hA hd

end LogRank.PPT.Packing
