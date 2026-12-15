module
public import LogRank.MixedAnd.Batch
public import LogRank.MixedAnd.Smooth

/-!
# Recursion on rank mass

A phase ends once the mass is at most 3/4 of its initial value.
Failed batches decrease the mass without changing the anchor.
A successful batch ends the phase, using at most one smooth reduction.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset Fractional
open scoped Classical

variable {I X Y A : Type} [DecidableEq I] {G : Game I X Y A}
  {d b c k m n : ℕ}

def price (d c : ℕ) := smoothBits d c + width d * (2 * batchBits d)

lemma Game.evaluates.mono (h : G.evaluates c b) (hk : k ≤ b) : G.evaluates c k :=
  fun Z hz => h Z (hz.mono hk)

private lemma failure_budget {w a r u : ℕ}
    (h : 4 * w * a ≤ (3 * w + (k+1)) * m)
    (ha : 3 * m < 4 * a) (hu : a < w * u) (hr : r + u ≤ a) :
    4 * w * r ≤ (3 * w + k) * m := by
  have h₁ := (Nat.mul_le_mul_left (4*w) hr).trans h
  rw [Nat.mul_add,← Nat.add_assoc,Nat.add_mul (3*w+k),one_mul] at h₁
  rw [Nat.mul_assoc 4 w u] at h₁
  omega

namespace Node
variable [Fintype I] (N : Node G)

theorem phase (hc : G.K.card + 1 ≤ 2^d) (hd : 1 ≤ d)
    (he : G.evaluates c (b + labels d + 1)) (hb : N.covered b)
    (hm : N.L ≤ m) (hk : 4 * width d * N.L ≤ (3 * width d + k) * m)
    (h : ∀ B : Node G, B.covered (b + labels d) → 4 * B.L ≤ 3 * m →
      On G.out B.U B.V n) :
    On G.out N.U N.V (n + smoothBits d c + k * (2 * batchBits d)) := by
  induction k generalizing N with
  | zero =>
    have hr : 4 * N.L ≤ 3 * m := by
      apply Nat.le_of_mul_le_mul_left _ (width_pos hd)
      rw [add_zero] at hk
      convert hk using 1 <;> ring
    exact (h N (Covered.mono hb (Nat.le_add_right ..)) hr).mono (by omega)
  | succ k ih =>
    by_cases hl : 4 * N.L ≤ 3 * m
    · exact (h N (Covered.mono hb (Nat.le_add_right ..)) hl).mono (by omega)
    obtain ⟨D,hD,hf,hcov,hstop⟩ := N.batch hd hc
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine probe G.P G.Q D hD ?_ ?_
    · intro u hu U hU V hV hno
      have hm' := (N.mass_le hU hV).trans hm
      exact ih (N.narrow hU hV) hb hm' (failure_budget hk (lt_of_not_ge hl)
        (hf u hu) (N.absent hU hV hno))
    let B := N.shift (D.biUnion id)
    have hB : B.covered (b + labels d) := Covered.join hb hcov
    rcases hstop with hdrop | hs
    · exact (h B hB (hdrop.trans (Nat.mul_le_mul_left _ hm))).mono (by omega)
    refine (B.smooth hc hd he hB hs ?_).mono (Nat.le_add_right ..)
    intro U hU V hV hdrop
    exact h (B.narrow hU hV) hB
      (hdrop.trans (Nat.mul_le_mul_left _ ((N.shift_le _).trans hm)))

theorem play (hc : G.K.card + 1 ≤ 2^d) (hd : 1 ≤ d)
    (p : ℕ) (he : G.evaluates c (b + p * labels d + 1)) (hb : N.covered b)
    (hp : 3^p * N.L < 4^p) :
    On G.out N.U N.V (c + p * price d c) := by
  induction p generalizing b N with
  | zero =>
    simp only [pow_zero,one_mul] at hp
    rw [zero_mul,add_zero]
    exact N.zero (by omega) (he _ (Covered.mono hb (by omega)))
  | succ p ih =>
    have hcost : b + (p+1) * labels d + 1 = b + labels d + p * labels d + 1 := by ring
    rw [hcost] at he
    have he' : G.evaluates c (b + labels d + 1) := he.mono (by omega)
    rw [Nat.succ_mul,← add_assoc]
    have heq : 4 * width d * N.L ≤ (3 * width d + width d) * N.L := by
      apply le_of_eq
      ring
    refine (N.phase hc hd he' hb le_rfl heq
      (n := c + p * price d c) ?_).mono (by rw [price]; omega)
    intro B hB hdrop
    apply ih B he hB
    apply Nat.lt_of_mul_lt_mul_left (a := 4)
    calc
      4 * (3^p * B.L) = 3^p * (4 * B.L) := by ring
      _ ≤ 3^p * (3 * N.L) := Nat.mul_le_mul_left _ hdrop
      _ = 3^(p+1) * N.L := by ring
      _ < 4^(p+1) := hp
      _ = 4 * 4^p := pow_succ' _ _

end Node
end LogRank.MixedAnd
