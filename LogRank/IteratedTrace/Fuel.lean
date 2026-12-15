module
public import LogRank.IteratedTrace.Space

/-! Integer progress bounds for the two kinds of moves. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}

def Fuel (m t u : ℕ) : Prop := u * (m-1)^t < m^t

lemma Fuel.mono (hf : Fuel m t u) (ha : a ≤ u) : Fuel m t a :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ ha) hf

lemma Fuel.zero (hf : Fuel m 0 u) : u = 0 := by
  simpa [Fuel] using hf

lemma Fuel.next (hf : Fuel m (t+1) u) (hl : m*a+u ≤ m*u) : Fuel m t a := by
  have hp : m*a ≤ (m-1)*u := by
    rw [Nat.sub_mul,one_mul]
    omega
  unfold Fuel at *
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le m)
  calc
    _ = (m*a)*(m-1)^t := by ring
    _ ≤ (m-1)*u*(m-1)^t := Nat.mul_le_mul_right _ hp
    _ = u*(m-1)^(t+1) := by ring
    _ < m^(t+1) := hf
    _ = _ := by ring

lemma bernoulli (a t : ℕ) : (a+t)*a^t ≤ a*(a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = (a+t)*a^t*a + a^t*a := by ring
      _ ≤ a*(a+1)^t*a + (a+1)^t*a :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by ring

lemma double (hm : 2 ≤ m) : 2*(m-1)^m ≤ m^m := by
  have hh := bernoulli (m-1) m
  rw [Nat.sub_add_cancel (by omega)] at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m-1 by omega)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (show (m-1)*2 ≤ m-1+m by omega)).trans hh

lemma logs_pos (d : ℕ) : 1 ≤ logs d := Nat.clog_pos (by decide) (by omega)
lemma lt_logs (d : ℕ) : d < 2^logs d :=
  lt_of_lt_of_le (by omega : d < 2+d) (Nat.le_pow_clog (by decide) _)

lemma fuel (hm : 2 ≤ m) (hd : u ≤ d) : Fuel m (m*logs d) u := by
  unfold Fuel
  have hh := Nat.pow_le_pow_left (double hm) (logs d)
  rw [mul_pow,← pow_mul,← pow_mul] at hh
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (lt_of_le_of_lt hd (lt_logs d)) (pow_pos (by omega) _)) hh

def charge (k N t h c : ℕ) :=
  c + t * logs N + h * (logs N + logs (N^k) + 1)

lemma low_charge (k N t h c : ℕ) :
    charge k N t h c + logs N = charge k N (t+1) h c := by
  unfold charge
  ring

lemma high_charge (k N t h c : ℕ) :
    charge k N t h c + 1 + logs (N^k) + logs N = charge k N t (h+1) c := by
  unfold charge
  ring

end LogRank.IteratedTrace
