module
public import LogRank.PrivateWalk.Certificate

/-! One power of the step cost per height. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


def charge (K d k : ℕ) := (1024*K^2*d)^k

lemma charge_step (hk : 1 ≤ k) (hk' : k+1 ≤ K) (hd : 1 ≤ d) (hc : c ≤ d) :
    nextCost d (k+1) c (charge K d k) ≤ charge K d (k+1) := by
  let D := charge K d k
  have hp : 1 ≤ K := by omega
  have hv : 1 ≤ K^2 := Nat.one_le_pow _ _ hp
  have hD : K^2*d ≤ D := by
    refine le_trans ?_ (Nat.le_self_pow (by omega : k ≠ 0) (1024*K^2*d))
    exact Nat.mul_le_mul_right _ (by omega)
  have h₁ : d ≤ D := (Nat.le_mul_of_pos_left _ hv).trans hD
  have h₂ := Nat.mul_le_mul_right d (Nat.pow_le_pow_left hk' 2)
  have h₃ : spaceCost (k+1) d ≤ 7*D := by
    unfold spaceCost
    linarith only [hD,h₁,h₂,hd]
  have ha := Nat.mul_le_mul (show D+1+(c+1) ≤ 4*D by omega) hk'
  have hb : D ≤ K*D := Nat.le_mul_of_pos_left D hp
  have h₄ : traceCost c (k+1) D ≤ 5*K*D := by
    unfold traceCost
    linarith only [ha,hb,h₁,hd]
  have h₅ : spaceCost (k+1) d + (traceCost c (k+1) D + traceCost c (k+1) D) ≤ 17*K*D := by
    linarith only [h₃,h₄,hb]
  have h₆ := Nat.mul_le_mul (show d+1 ≤ 2*d by omega) h₅
  refine h₆.trans ?_
  rw [charge,pow_succ']
  change _ ≤ 1024*K^2*d*D
  have hm := Nat.mul_le_mul_right (d*D) (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) K)
  linarith only [hm,Nat.zero_le (K^2*d*D)]

variable [Fintype X] [Fintype Y]
variable [AddCommGroup E] [Module ℝ E] {s : ℕ → X → Y → E} {w : Test E}


omit [Fintype X] [Module ℝ E] in
lemma Lower.mono (h : Lower w s m k D) (hd : D ≤ n) : Lower w s m k n :=
  fun A => (h A).mono hd

theorem induction_step (hw : Rules w s m b) (hp : PolynomialTest w)
    (hs : PrivateSteps s m c) (hc : c ≤ d)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hkd : k ≤ d) (hkb : k ≤ b) :
    Lower w s m (k+1) (charge K d k) := by
  have hd : 1 ≤ d := by omega
  induction k, hk using Nat.le_induction with
  | base => exact single hw.pair s m _
  | succ k hk ih =>
    have hl := ih (by omega) (by omega) (by omega)
    exact (step hw hp hs (by omega) hkb hc hkd hl).mono (charge_step hk hkK hd hc)

theorem solve (hw : Rules w s m b) (hp : PolynomialTest w)
    (hs : PrivateSteps s m c) (hk : 1 ≤ k) (hkb : k ≤ b) :
    Lower w s m (k+1) (budget c k) := by
  let K := max 2 k
  let d := max K (c+1)
  have hl := induction_step (K := K) (d := d) hw hp hs
    (by unfold d; omega) hk (le_max_right _ _) (by unfold d K; omega) hkb
  have hK : 2 ≤ K := le_max_left _ _
  have hd : 1 ≤ d := by unfold d; omega
  exact hl.mono (Nat.pow_le_pow_right (by positivity : 0 < 1024*K^2*d) (le_max_right 2 k))

lemma budget_max (c k : ℕ) : budget c (max 1 k) = budget c k := by
  unfold budget
  rw [show max 2 (max 1 k) = max 2 k by omega]

end LogRank.PrivateWalk
