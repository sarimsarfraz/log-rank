module

public import LogRank.SectionDescent.Descent

/-!
# Ranking the hard branches of the constant-coset protocol
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {r : ℕ} {K B : ℝ}

namespace Scale

/-- Recurse with a fixed rank ceiling. Each hard branch from the constant-coset
protocol lives on the subgroup and has at most half the current rank, rounded up. -/
theorem protocol_aux (h : Scale r K) (hi : Inverse) (n : ℕ) :
    ∀ (G : Type) [Group G] [Fintype G], Sections.Small G (K^7) →
      ∀ f : G → Bool, (productMatrix f).rank ≤ r → (productMatrix f).rank ≤ 2^n →
      Protocol (fun x y => f (x*y)) (2 + n * (2 * ⌊K^1521 + 1⌋₊)) := by
  induction n with
  | zero =>
    intro G _ _ _ f _ hn
    have h₀ := Products.rank_pos f
    rw [pow_zero] at hn
    simpa only [zero_mul, add_zero] using rank_one_protocol f (by omega)
  | succ n ih =>
    intro G _ _ hs f hr hn
    obtain ⟨g,H,hg,hH⟩ := h.coset hi hs f hr
    let k := 2 + n * (2 * ⌊K^1521 + 1⌋₊)
    have hm : Nat.clog 2 H.index ≤ ⌊K^1521 + 1⌋₊ :=
      Nat.le_floor ((ceil_bits Subgroup.index_pos).trans (add_le_add hH le_rfl))
    refine (constant_coset_step f g H hg k ?_).mono ?_
    · intro u v h'
      let F (x : H) := f (u * x * v)
      have hr' : (productMatrix F).rank ≤ r := (product_rank_restriction f u v H).trans hr
      refine ih H (hs.subgroup H) F hr' ?_
      rw [pow_succ] at hn
      change 2 * (productMatrix F).rank ≤ (productMatrix f).rank + 1 at h'
      omega
    unfold k
    rw [Nat.succ_mul n]
    omega

lemma protocol_cost (h : Scale r K) :
    ((2 + Nat.clog 2 r * (2 * ⌊K^1521 + 1⌋₊) : ℕ) : ℝ) ≤ K^1523 := by
  have hp := h.pos
  have hc : (Nat.clog 2 r:ℝ) ≤ 2 * K :=
    (Solvable.clog_le h.rank).trans (mul_le_mul_of_nonneg_left h.le (by norm_num))
  have hf : (⌊K^1521 + 1⌋₊:ℝ) ≤ 2 * K^1521 :=
    (Nat.floor_le (by positivity)).trans (by linarith only [h.one_pow 1521])
  have ht : 10 ≤ K := by linarith only [h.large]
  rw [Nat.cast_add, Nat.cast_two, Nat.cast_mul, Nat.cast_mul, Nat.cast_two]
  linarith only [mul_le_mul hc hf (Nat.cast_nonneg _) (by positivity), h.one_pow 1522,
    mul_le_mul_of_nonneg_right ht (pow_nonneg h.pos.le 1522)]

theorem protocol (h : Scale r K) (hi : Inverse) (hs : Sections.Small G (K^7))
    (f : G → Bool) (hr : (productMatrix f).rank ≤ r) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧ (n:ℝ) ≤ K^1523 :=
  ⟨_, h.protocol_aux hi _ G hs f hr (hr.trans (Nat.le_pow_clog (by decide) r)), h.protocol_cost⟩

end Scale

end LogRank.SectionDescent
