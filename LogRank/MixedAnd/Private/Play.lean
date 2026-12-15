module
public import LogRank.MixedAnd.Private.Survival

/-!
# Communication cost for private polynomials

In each step one player reports a deletion round and a list of
at most k supports. The public dictionary then loses at least a
1/(5k) fraction. We charge at most 5k steps per factor of two.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd.Private
open Finset Fractional
open scoped Classical

variable {I X Y : Type} [DecidableEq I] {q d m n : ℕ}

def bits (d q : ℕ) := (1+d) * length d q + 1

omit [DecidableEq I] in
lemma message_cost {S : Finset (Finset I)} (hS : S.card + 1 ≤ 2^d) (q : ℕ) :
    (length d q + 1) * (words S (length d q)).card < 2^bits d q := by
  unfold bits
  refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  rw [add_mul 1 d,one_mul,pow_add,pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self
    ((card_words _ _).trans (Nat.pow_le_pow_left hS _))

namespace State
variable {P : X → Finset I} {f : X → Y → Bool} (N : State q P f)

lemma step (hS : N.S.card + 1 ≤ 2^d) (hp : 0 < N.S.card)
    (h : ∀ M : State q P f, ratio d q * M.S.card + N.S.card ≤ ratio d q * N.S.card →
      On f M.U M.V n) : On f N.U N.V (n + bits d q) := by
  let C := ratio d q
  let E := words N.S (length d q)
  have hc := message_cost hS q
  by_cases hl : ((N.left C).pool N.S (length d q) (length d q + 1)).Nonempty
  · have hr := N.impossible hS hp hl
    apply On.flip (f := fun y x => f x y)
    refine send_deleted E (N.right C).accepts (N.bigR C) hc hr ?_
    intro V hv hn
    obtain ⟨M,hu,hv,hm⟩ := N.smaller_right hv hn
    rw [← hu,← hv]
    exact (h M hm).flip
  refine send_deleted E (N.left C).accepts (N.bigL C) hc hl ?_
  intro U hu hn
  obtain ⟨M,hu,hv,hm⟩ := N.smaller_left hu hn
  rw [← hu,← hv]
  exact h M hm

private lemma shrink (hS : N.S.card + 1 ≤ 2^d) (hm : 0 < m) (k : ℕ)
    (hk : ratio d q * N.S.card < (ratio d q + k) * m)
    (h : ∀ M : State q P f, M.S.card < m → On f M.U M.V n) :
    On f N.U N.V (n + k * bits d q) := by
  induction k generalizing N with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [Nat.zero_mul,Nat.add_zero]
    exact h N (Nat.lt_of_mul_lt_mul_left hk)
  | succ k ih =>
    by_cases hc : N.S.card < m
    · exact (h N hc).mono (Nat.le_add_right ..)
    have hr := le_of_not_gt hc
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply N.step hS (hm.trans_le hr)
    intro M hM
    have hle := Nat.le_of_mul_le_mul_left ((Nat.le_add_right ..).trans hM) (ratio_pos d q)
    apply ih M ((Nat.succ_le_succ hle).trans hS)
    rw [← Nat.add_assoc,Nat.succ_mul] at hk
    omega

theorem play (p : ℕ) (hp : p ≤ d) (hs : N.S.card < 2^p) :
    On f N.U N.V (1 + p * (ratio d q * bits d q)) := by
  induction p generalizing N with
  | zero =>
    rw [zero_mul,add_zero]
    exact N.finish (by simpa using hs)
  | succ p ih =>
    have he := hs.trans_le (Nat.pow_le_pow_right (by decide) hp)
    have h : ratio d q * N.S.card < (ratio d q + ratio d q) * 2^p := by
      rw [← two_mul,mul_comm 2,mul_assoc,← pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hs (ratio_pos ..)
    rw [Nat.succ_mul,← add_assoc]
    exact N.shrink he (by positivity) _ h (fun M hm => ih M (by omega) hm)

end State

lemma cost (hd : 1 ≤ d) (hq : 1 ≤ q) :
    1 + d * (ratio d q * bits d q) ≤ 2000 * q^4 * d^6 := by
  have h : 1 ≤ (d*q)^2 := one_le_pow₀ (Nat.mul_pos hd hq)
  have hk : length d q ≤ 8 * (d*q)^2 := by unfold length; omega
  have hr : ratio d q ≤ 40 * (d*q)^2 := by unfold ratio; omega
  have h₁ := Nat.mul_le_mul (show 1+d ≤ 2*d by omega) hk
  have h₂ := Nat.mul_pos hd h
  have hb : bits d q ≤ 17 * d * (d*q)^2 := by
    unfold bits
    rw [show 2*d*(8*(d*q)^2) = 16*(d*(d*q)^2) by ring] at h₁
    rw [Nat.mul_assoc 17]
    omega
  have hp := Nat.mul_le_mul_left d (Nat.mul_le_mul hr hb)
  have h₃ := Nat.mul_pos (Nat.one_le_pow 4 q hq) (Nat.one_le_pow 6 d hd)
  ring_nf at hp h₃ ⊢
  omega

end LogRank.MixedAnd.Private
