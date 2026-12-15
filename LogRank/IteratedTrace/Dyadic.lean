module
public import LogRank.IteratedTrace.Halve

/-! Dyadic thresholds that remove the logarithmic loss from the row deletions. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}

/-- A block at scale q and offset b allows dimensions strictly below
q^h 2^b (r+1). At b = h it is the next scale with offset zero. -/
def limit (q h b r : ℕ) := q^h * 2^b * (r+1)

def price (k N q h b c : ℕ) :=
  c + k*(2*q)*(h+b)*logs N + h*(1+logs (N^k))

lemma price_succ (k N q h b c : ℕ) :
    price k N q h (b+1) c = price k N q h b c + k*(2*q)*logs N := by
  unfold price
  ring

lemma price_col (k N q h b c : ℕ) :
    price k N q h b c + 1 + logs (N^k) ≤ price k N q (h+1) b c := by
  unfold price
  rw [show h+1+b = (h+b)+1 by omega,Nat.succ_mul h,Nat.mul_succ]
  exact le_trans (le_of_eq (by ring :
      _ = c + k*(2*q)*(h+b)*logs N + (h*(1+logs (N^k)) + (1+logs (N^k)))))
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _)) _) _)

lemma limit_row (q h b r : ℕ) : limit q h (b+1) r = 2 * limit q h b r := by
  unfold limit
  ring

lemma limit_col (q h b r : ℕ) : 2 * limit q (h+1) b r = (2*q) * limit q h b r := by
  unfold limit
  ring

lemma scale (k N q h r c : ℕ) :
    limit (q*2) h 0 r = limit q h h r ∧
      price k N (q*2) h 0 c = price k N q h h c := by
  unfold price limit
  rw [mul_pow]
  constructor <;> ring

variable [NeZero k] [Fintype X] [Fintype I]

lemma Below.row (hq : 1 ≤ q)
    (base : Below D k F (h+1) (limit q (h+1) b r)
      (price k (Fintype.card I) q (h+1) b c))
    (more : Below D k F h (limit q h b r) (price k (Fintype.card I) q h b c)) :
    Below D k F (h+1) (limit q (h+1) (b+1) r) (price k (Fintype.card I) q (h+1) (b+1) c) := by
  rw [limit_row,price_succ]
  exact halve (le_trans (by omega : 2 ≤ 2*q)
    (Nat.le_mul_of_pos_left _ (NeZero.pos k))) (limit_col ..).le base more (price_col ..)

theorem dyadic (hf : Finish F r c) (a h b : ℕ) (hb : b ≤ h) :
    Below D k F h (limit (2^a) h b r)
      (price k (Fintype.card I) (2^a) h b c) := by
  induction h generalizing a b with
  | zero =>
    intro V S T hp hu
    have : b = 0 := by omega
    simp [limit,this] at hu
    apply (hf S T (hp.rank.trans hu)).mono
    simp [price,this]
  | succ h ih =>
    induction a generalizing b with
    | zero =>
      induction b with
      | zero =>
        intro V S T hp hu
        simp [limit] at hu
        apply (hf S T (hp.rank.trans hu)).mono
        unfold price
        omega
      | succ b ip => exact Below.row (by simp) (ip (by omega)) (ih 0 b (by omega))
    | succ a iscale =>
      induction b with
      | zero =>
        obtain ⟨hv,hp⟩ := scale k (Fintype.card I) (2^a) (h+1) r c
        rw [pow_succ,hv,hp]
        exact iscale _ le_rfl
      | succ b ip =>
        exact Below.row (Nat.one_le_pow _ _ (by decide)) (ip (by omega)) (ih (a+1) b (by omega))

theorem dyadic_reduction (hp : Ready D k F h S T V) (hf : Finish F r c)
    (ha : dim V S < (2^a)^h*(r+1)) :
    BobOn F S T (price k (Fintype.card I) (2^a) h 0 c) :=
  dyadic hf a h 0 (Nat.zero_le _) hp (by simpa [limit] using ha)

end LogRank.IteratedTrace
